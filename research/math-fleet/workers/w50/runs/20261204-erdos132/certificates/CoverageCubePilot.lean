module
public import CoverageCubes
public import CoverageCatalogue
public section
namespace Erdos132.Coverage.ProofN10P5521B102
open Erdos132.Coverage Erdos132.Coverage.Cubes Erdos132.Coverage.Catalogue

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
