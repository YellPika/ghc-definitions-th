{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE UnicodeSyntax #-}
{-# LANGUAGE ViewPatterns #-}

module GHC.Definitions.TH (
  Config (..),
  autoConfig,
  defaultConfig,
  makeDefinitions,
  makeDefinitionsWithConfig,
  makePattern,
) where

import Data.Char (toLower)
import Data.Constraint (Dict (..))
import Data.Maybe (fromMaybe)

import Language.Haskell.TH.Lib (
  appE,
  bang,
  bangType,
  bindS,
  clause,
  conT,
  cxt,
  dataD,
  doE,
  explBidir,
  fieldExp,
  forallT,
  funD,
  implicitParamBindD,
  implicitParamT,
  implicitParamVarE,
  letS,
  noBindS,
  noSourceStrictness,
  noSourceUnpackedness,
  normalB,
  patSynD,
  patSynSigD,
  prefixPatSyn,
  recC,
  recConE,
  sigD,
  tySynD,
  varBangType,
  varE,
  varP,
  varT,
 )
import Language.Haskell.TH.Syntax (
  Dec,
  Exp,
  Info (..),
  Lift (..),
  Name,
  Pat,
  Q,
  Quasi (..),
  Stmt,
  Type (..),
  VarBangType,
  mkName,
  nameBase,
  nameModule,
 )

import qualified GHC.Core.Class as GHC
import qualified GHC.Plugins as GHC
import qualified GHC.Tc.Plugin as GHC

data Config = Config
  { recordName ∷ String
  , implicitName ∷ String
  , constraintName ∷ String
  , functionName ∷ String
  , operatorTable ∷ [(Char, String)]
  }

autoConfig ∷ String → Config
autoConfig name =
  Config
    { recordName = name ++ "Record"
    , implicitName = lower name
    , constraintName = name
    , functionName = "find" ++ name
    , operatorTable =
        [ ('+', "Plus")
        , ('-', "Minus")
        , ('*', "Star")
        , ('=', "Equals")
        , ('#', "Hash")
        , ('!', "Bang")
        , ('@', "At")
        , ('$', "Dollar")
        , ('%', "Percent")
        , ('^', "Accent")
        , ('&', "And")
        , ('<', "Less")
        , ('>', "Greater")
        , ('?', "Question")
        , ('|', "Pipe")
        , ('/', "Slash")
        , ('\\', "Backslash")
        , ('.', "Dot")
        , ('~', "Tilde")
        ]
    }

defaultConfig ∷ Config
defaultConfig = autoConfig "Definitions"

data DefinitionKind
  = DefinitionClass
  | DefinitionVar
  | DefinitionTyCon
  | DefinitionDataCon
  deriving Eq

kindOf ∷ Info → DefinitionKind
kindOf info = case info of
  ClassI{} → DefinitionClass
  ClassOpI{} → DefinitionVar
  TyConI{} → DefinitionTyCon
  FamilyI{} → DefinitionTyCon
  PrimTyConI{} → DefinitionTyCon
  DataConI{} → DefinitionDataCon
  VarI{} → DefinitionVar
  PatSynI{} → error "Don't know what to do with pattern synonyms yet..."
  TyVarI{} → error "Unexpected type variable name"

-- | Given a list of names @names@, @makeDefinitions@ constructs the following:
--
-- 1. A constraint @Definitions@.
-- 2. A function @findDefinitions ∷ 'GHC.TcPluginM' ('Dict' Definitions)@
-- 3. For each @name ∈ names@, a function @name⟨type⟩ ∷ Definitions ⇒
--    ⟨type⟩@, where @⟨type⟩@ is determined by whatever @name@ refers to, i.e. a
--    data constructor @('GHC.DataCon')@, function or value @('GHC.Var')@, or
--    type constructor @('GHC.TyCon')@.
makeDefinitions ∷ [Name] → Q [Dec]
makeDefinitions = makeDefinitionsWithConfig defaultConfig

-- | Like 'makeDefinitions', but allows some control over the generated names.
makeDefinitionsWithConfig ∷ Config → [Name] → Q [Dec]
makeDefinitionsWithConfig
  Config
    { recordName = (mkName → recordN)
    , implicitName = implicitN
    , constraintName = (mkName → constraintN)
    , functionName = (mkName → functionN)
    , operatorTable = opTable
    }
  names = do
    defs ← traverse (\name → (,) name <$> getKind name) names
    concat
      <$> sequence
        [ mkConstraintTy
        , mkRecordTy defs
        , mkFunction defs
        , concat <$> traverse mkAccessor defs
        ]
   where
    getKind ∷ Quasi m ⇒ Name → m DefinitionKind
    getKind name = kindOf <$> qReify name

    mkConstraintTy ∷ Q [Dec]
    mkConstraintTy = pure <$> tySynD constraintN [] (implicitParamT implicitN (conT recordN))

    mkRecordTy ∷ [(Name, DefinitionKind)] → Q [Dec]
    mkRecordTy defs = pure <$> dataD (cxt []) recordN [] Nothing [recC recordN (map mkField defs)] []

    accessorSuffix ∷ DefinitionKind → String
    accessorSuffix kind = case kind of
      DefinitionClass → "Class"
      DefinitionVar → "Var"
      DefinitionTyCon → "TyCon"
      DefinitionDataCon → "DataCon"

    accessorName ∷ DefinitionKind → Name → Name
    accessorName kind name =
      mkName . lower $ alphaNumNameBase name ++ accessorSuffix kind

    fieldName ∷ String → DefinitionKind → Name → Name
    fieldName prefix kind name =
      mkName (prefix ++ nameBase (accessorName kind name))

    mkField ∷ (Name, DefinitionKind) → Q VarBangType
    mkField (name, kind) =
      varBangType
        (fieldName "_" kind name)
        ( bangType
            (bang noSourceUnpackedness noSourceStrictness)
            (mkFieldType kind)
        )

    mkFieldType ∷ DefinitionKind → Q Type
    mkFieldType kind = case kind of
      DefinitionClass → [t|GHC.Class|]
      DefinitionVar → [t|GHC.Var|]
      DefinitionTyCon → [t|GHC.TyCon|]
      DefinitionDataCon → [t|GHC.DataCon|]

    mkFunction ∷ [(Name, DefinitionKind)] → Q [Dec]
    mkFunction defs =
      sequence
        [ sigD functionN [t|GHC.TcPluginM (Dict $(conT constraintN))|]
        , funD
            functionN
            [ clause
                []
                ( normalB
                    ( doE
                        ( map mkFunctionStmt defs
                            ++ [ letS [implicitParamBindD implicitN (recConE recordN (map mkRecordExp defs))]
                               , noBindS [e|pure Dict|]
                               ]
                        )
                    )
                )
                []
            ]
        ]

    mkFunctionStmt ∷ (Name, DefinitionKind) → Q Stmt
    mkFunctionStmt (name, kind) =
      bindS (varP (fieldName "__" kind name)) (mkFunctionExp kind name)

    mkFunctionExp ∷ DefinitionKind → Name → Q Exp
    mkFunctionExp kind name =
      let md = maybe (error "mkFunctionExp: expected a top-level name") lift (nameModule name)
          on = lift (alphaNumNameBase name)
       in case kind of
            DefinitionClass → [e|lookupClass $md $on|]
            DefinitionVar → [e|lookupVar $md $on|]
            DefinitionTyCon → [e|lookupTyCon $md $on|]
            DefinitionDataCon → [e|lookupDataCon $md $on|]

    mkRecordExp ∷ (Name, DefinitionKind) → Q (Name, Exp)
    mkRecordExp (name, kind) =
      fieldExp (fieldName "_" kind name) (varE (fieldName "__" kind name))

    mkAccessor ∷ (Name, DefinitionKind) → Q [Dec]
    mkAccessor (name, kind) = do
      let acc = accessorName kind name
          defaultDefs =
            [ sigD acc [t|$(conT constraintN) ⇒ $(mkFieldType kind)|]
            , funD
                acc
                [ clause
                    []
                    ( normalB
                        (appE (varE (fieldName "_" kind name)) (implicitParamVarE implicitN))
                    )
                    []
                ]
            ]
          promotedDefs =
            [ sigD (mkPromotedAccessorName name) [t|$(conT constraintN) ⇒ GHC.TyCon|]
            , funD (mkPromotedAccessorName name) [clause [] (normalB [e|GHC.promoteDataCon $(varE acc)|]) []]
            ]
      sequence (defaultDefs ++ (if kind == DefinitionDataCon then promotedDefs else []))

    mkPromotedAccessorName ∷ Name → Name
    mkPromotedAccessorName name = mkName ("promoted" ++ alphaNumNameBase name ++ "TyCon")

    alphaNumNameBase ∷ Name → String
    alphaNumNameBase = concatMap (\c → fromMaybe [c] (lookup c opTable)) . nameBase

-- | Constructs a pattern synonym for a given 'GHC.TyCon', 'GHC.DataCon', or
-- 'GHC.Var'.
makePattern ∷ String → Name → Q [Dec]
makePattern (mkName → patName) valName = do
  x ← qNewName "x"
  ty ← qReifyType valName
  sequence
    [ patSynSigD patName (mkPatternType ty)
    , patSynD
        patName
        (prefixPatSyn [x])
        (explBidir [clause [varP x] (normalB (mkPatternExp ty (varE x))) []])
        (mkPatternPat ty (varP x))
    ]
 where
  mkPatternType ∷ Type → Q Type
  mkPatternType (ForallT _ ctxt ty) = forallT [] (pure ctxt) (mkPatternType ty)
  mkPatternType (ConT name)
    | name == ''GHC.TyCon
        || name == ''GHC.Class =
        [t|[GHC.Type] → GHC.Type|]
    | name == ''GHC.Var
        || name == ''GHC.DataCon =
        qNewName "a" >>= \a → [t|[GHC.Expr $(varT a)] → GHC.Expr $(varT a)|]
  mkPatternType ty = error ("Unexpected type: " ++ show ty)

  mkPatternPat ∷ Type → Q Pat → Q Pat
  mkPatternPat (ForallT _ _ ty) pat = mkPatternPat ty pat
  mkPatternPat (ConT name) pat
    | name == ''GHC.TyCon = [p|(GHC.splitTyConApp_maybe → Just ((== $(varE valName)) → True, $pat))|]
    | name == ''GHC.Class = [p|(GHC.splitTyConApp_maybe → Just ((== GHC.classTyCon $(varE valName)) → True, $pat))|]
    | name == ''GHC.Var = [p|(GHC.collectArgs → (GHC.Var ((== $(varE valName)) → True), $pat))|]
    | name == ''GHC.DataCon = [p|(GHC.collectArgs → (GHC.Var ((== GHC.dataConWorkId $(varE valName)) → True), $pat))|]
  mkPatternPat ty _ = error ("Unexpected type: " ++ show ty)

  mkPatternExp ∷ Type → Q Exp → Q Exp
  mkPatternExp (ForallT _ _ ty) pat = mkPatternExp ty pat
  mkPatternExp (ConT name) pat
    | name == ''GHC.TyCon = [e|GHC.mkTyConApp $(varE valName) $pat|]
    | name == ''GHC.Class = [e|GHC.mkTyConApp (GHC.classTyCon $(varE valName)) $pat|]
    | name == ''GHC.Var = [e|GHC.mkApps (GHC.Var $(varE valName)) $pat|]
    | name == ''GHC.DataCon = [e|GHC.mkConApp $(varE valName) $pat|]
  mkPatternExp ty _ = error ("Unexpected type: " ++ show ty)

lookupClass ∷ String → String → GHC.TcPluginM GHC.Class
lookupClass mn on = do
  md ← lookupModule mn
  GHC.tcLookupClass =<< GHC.lookupOrig md (GHC.mkClsOcc on)

lookupTyCon ∷ String → String → GHC.TcPluginM GHC.TyCon
lookupTyCon mn on = do
  md ← lookupModule mn
  GHC.tcLookupTyCon =<< GHC.lookupOrig md (GHC.mkTcOcc on)

lookupDataCon ∷ String → String → GHC.TcPluginM GHC.DataCon
lookupDataCon mn on = do
  md ← lookupModule mn
  GHC.tcLookupDataCon =<< GHC.lookupOrig md (GHC.mkDataOcc on)

lookupVar ∷ String → String → GHC.TcPluginM GHC.Var
lookupVar mn on = do
  md ← lookupModule mn
  GHC.tcLookupId =<< GHC.lookupOrig md (GHC.mkVarOcc on)

lookupModule ∷ String → GHC.TcPluginM GHC.Module
lookupModule mn = do
  result ← GHC.findImportedModule (GHC.mkModuleName mn) noPkgQual
  case result of
    GHC.Found _ md → pure md
    GHC.FoundMultiple modules → failWith ("ambiguous module: " ++ show (map (GHC.moduleName . fst) modules))
    GHC.NoPackage _ → failWith "package not found"
    GHC.NotFound{} → failWith "module not found"
 where
  failWith reason = do
    GHC.tcPluginTrace "[ghc-definitions-th]" (GHC.text ("Could not locate module " ++ mn))
    error ("lookupModule: failed for " ++ mn ++ ": " ++ reason)

#if MIN_VERSION_ghc(9,3,0)
noPkgQual ∷ GHC.PkgQual
noPkgQual = GHC.NoPkgQual
#else
noPkgQual ∷ Maybe GHC.FastString
noPkgQual = Nothing
#endif

lower ∷ String → String
lower "" = ""
lower (x : xs) = toLower x : xs
