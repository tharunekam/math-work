import CanonicalCase1212Original

open Green17Bridge Green17Bridge.Historical
open GreenHitting.CanonicalCase1212

set_option maxRecDepth 300000
set_option maxHeartbeats 0

private theorem prefix_excludes (c : List (Literal Nat))
    (contains : sourceGuard.all (fun l => c.contains l) = true) :
    ExcludesCube counterexampleCNF c := by
  intro f hf hm
  apply signedOriginal f hf
  intro l hl
  exact hm l (by simpa using List.all_eq_true.mp contains l hl)

theorem prefix1211 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1211]!) :=
  prefix_excludes _ (by decide +kernel)

theorem prefix1213 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1213]!) :=
  prefix_excludes _ (by decide +kernel)

#print axioms prefix1211
#print axioms prefix1213
