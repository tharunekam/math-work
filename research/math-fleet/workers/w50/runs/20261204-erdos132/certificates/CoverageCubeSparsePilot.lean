module
public import CoverageCubes
public section
namespace Erdos132.Coverage.ProofN10P5521B102
open Erdos132.Coverage Erdos132.Coverage.Cubes

@[expose] def sites (i : Fin 5525) : Nat :=
  match i.val with
  | 51 => 5
  | 66 => 5
  | 232 => 5
  | _ => 0

@[expose] def codes (i : Fin 5525) : Nat :=
  match i.val with
  | 51 => 366928
  | 66 => 367184
  | 232 => 1047012
  | _ => 0

@[expose] def admitted (i : Fin 5525) : Bool :=
  match i.val with
  | 51 => true
  | 66 => true
  | 232 => true
  | _ => false

@[expose] def eligible (_ : Nat) := admitted
abbrev Parent := 3147022743509375416464
@[expose] def known : Partial 9 := (assign (assign (assign (fun _ => none) 0 1) 1 0) 2 2)

@[expose] def node68 : Tree 9 := Tree.branch 3 (Tree.leaf 1013309921144340531) (Tree.leaf 945755926197043266) (Tree.leaf 1013309921144340546) (Tree.leaf 175640390308921576)

@[expose] def tree : Tree 9 := node68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : verify (by decide) sites codes (eligible 10) Parent tree known = true := by decide

theorem result (r : Fin 9 → Fin 4) (h : Extends known r) : Cubes.Match sites codes (eligible 10) Parent r :=
  sound (by decide) sites codes (eligible 10) Parent tree known r checked h

#print axioms result
end Erdos132.Coverage.ProofN10P5521B102
