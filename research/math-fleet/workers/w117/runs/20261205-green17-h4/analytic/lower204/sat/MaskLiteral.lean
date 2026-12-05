import Lean.Elab.Term

/-! Elaborate the listed bit positions to an ordinary kernel natural-number literal. -/
open Lean Elab Term in
elab "maskBits%[" ns:num,* "]" : term => do
  let value := ns.getElems.foldl (fun acc k => acc ||| (1 <<< k.getNat)) (0 : Nat)
  return mkNatLit value
