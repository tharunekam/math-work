module
prelude
public import Lean.Environment
public import Lean.Setup

open Lean

private def requireConstant (env : Environment) (n : Name) : IO ConstantInfo :=
  match env.find? n with
  | some ci => pure ci
  | none => throw <| IO.userError s!"missing authentic declaration {n}"

private def fromModule (data : ModuleData) (n : Name) : IO ConstantInfo := do
  for nm in data.constNames, ci in data.constants do
    if nm == n then return ci
  throw <| IO.userError s!"authentic module lacks {n}"

private def localVar (n : Name) : Expr := .fvar ⟨n⟩

private def domain (e : Expr) : IO Expr := do
  let .forallE _ t _ _ := e | throw <| IO.userError "expected a function"
  return t

private def specialize (e arg : Expr) : IO Expr := do
  let .forallE _ _ t _ := e | throw <| IO.userError "cannot specialize binder"
  return t.instantiate1 arg

private def closeBinders (binders : List (Name × Expr)) (e : Expr) (proof : Bool) : Expr :=
  binders.foldr (fun (n,t) b =>
    let body := b.abstract #[localVar n]
    if proof then .lam n t body .default else .forallE n t body .default) e

public def main (args : List String) : IO UInt32 := do
  let [setupPath, originalFile] := args
    | throw <| IO.userError "expected module setup and the upstream public object"
  initSearchPath (← findSysroot)
  let sourceSetup ← ModuleSetup.load setupPath
  let parts ← readModuleDataParts #[originalFile]
  let some (officialData, _) := parts[0]? | throw <| IO.userError "missing original public object"
  let orig ← fromModule officialData `Erdos41.erdos_41
  let fullPredicate ← fromModule officialData `Erdos41.NtupleCondition
  let .defnInfo originalDefinition := fullPredicate
    | throw <| IO.userError "the official predicate must be a definition with its genuine body"
  let imports : Array Import := #[{ module := `UnfoldedCubicDeadline }, { module := `SecondEllipticCubicPrice }]
  let base ← importModules imports {} 0 (loadExts := false) (level := .exported) (arts := sourceSetup.importArts)
  let env ← match base.addDeclCore 0 200000 (.defnDecl originalDefinition) none (doCheck := true) with
    | .ok verified => pure verified
    | .error _ => throw <| IO.userError "stock kernel rejected the verbatim upstream definition"
  IO.println s!"REPLAYED ORIGINAL DEFINITION {originalDefinition.name}"
  let grid ← requireConstant env `Erdos41.SecondEllipticCubicPrice.cofinal
  let unique ← requireConstant env `Erdos41.UnfoldedCubicDeadline.indexed_unique
  let A := localVar `A
  let B := localVar `B
  let f := localVar `f
  let h := localVar `injective
  let sites := localVar `sites
  let aty ← domain orig.type
  let bty ← domain (← specialize orig.type A)
  let fty ← domain grid.type
  let g1 ← specialize grid.type f
  let ity ← domain g1
  let uniargs := #[mkConst `Nat,A,B,f]
  let mut u := unique.type
  for arg in uniargs do u ← specialize u arg
  let sty ← domain u
  let uniqueProof := mkAppN (mkConst unique.name) (uniargs.push sites)
  let body ← specialize (← specialize g1 h) uniqueProof
  let term := mkAppN (mkConst grid.name) #[f,h,uniqueProof]
  let binders := [(`A,aty),(`B,bty),(`f,fty),(`injective,ity),(`sites,sty)]
  let nm := `Erdos41.OriginalEllipticLabels.cofinal
  let type := closeBinders binders body false
  let value := closeBinders binders term true
  let decl := Declaration.thmDecl { name := nm, levelParams := [], type, value }
  match env.addDeclCore 0 200000 decl none (doCheck := true) with
  | .error ex =>
    match ex with
    | .unknownConstant _ name => throw <| IO.userError s!"unknown constant {name}"
    | .declTypeMismatch _ _ given => throw <| IO.userError s!"type mismatch: {given}"
    | .appTypeMismatch _ _ app ty actual => throw <| IO.userError s!"application mismatch: {app}; {ty}; {actual}"
    | _ => throw <| IO.userError "stock kernel rejected the composed cofinal theorem"
  | .ok checked =>
    let final ← requireConstant checked nm
    if final.type != type then throw <| IO.userError "registered type differs"
    IO.println s!"KERNEL PASS {nm}"
    IO.println s!"PROOF TERM {value}"
    IO.println s!"CHECKED TYPE {type}"
    IO.println s!"ORIGINAL MODULE CONSTANT COUNT {officialData.constants.size}"
    return 0
