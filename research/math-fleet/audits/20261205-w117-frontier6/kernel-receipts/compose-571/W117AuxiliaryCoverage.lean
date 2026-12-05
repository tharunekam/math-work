import Prefix18Original
import F6CatalogueCanonical
import SparseCase467
import SparseCase468

namespace Green17Bridge.Historical.W117Auxiliary
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def historicalGuard (i : Nat) : List (Literal Nat) := (historicalTree.guards [])[i]!

private def sharedPrefixGuards : List (List (Literal Nat)) :=
  (List.range 46).map (fun i => historicalGuard (1997 + i))

private def individualGuards : List (List (Literal Nat)) :=
  [historicalGuard 1265, historicalGuard 1343, historicalGuard 1403, historicalGuard 1404, historicalGuard 1405, historicalGuard 1454, historicalGuard 1463, historicalGuard 1534, historicalGuard 1543, historicalGuard 1608, historicalGuard 1609, historicalGuard 1670, historicalGuard 1726, historicalGuard 1727, historicalGuard 1774, historicalGuard 1838, historicalGuard 1839]

def auxiliaryGuards : List (List (Literal Nat)) := sharedPrefixGuards ++ individualGuards

private theorem frozen467 : ExcludesCube counterexampleCNF (historicalGuard 1838) := by
  intro f hf hm
  apply Green17Bridge.Sparse.excludes467 f hf
  have cover : Green17Bridge.Sparse.cube467.all
      (fun literal => (historicalGuard 1838).contains literal) = true := by decide +kernel
  intro literal h
  exact hm literal (by simpa using List.all_eq_true.mp cover literal h)

private theorem frozen468 : ExcludesCube counterexampleCNF (historicalGuard 1839) := by
  intro f hf hm
  apply Green17Bridge.Sparse.excludes468 f hf
  have cover : Green17Bridge.Sparse.cube468.all
      (fun literal => (historicalGuard 1839).contains literal) = true := by decide +kernel
  intro literal h
  exact hm literal (by simpa using List.all_eq_true.mp cover literal h)

theorem auxiliary_excludes (cube : List (Literal Nat)) (h : cube ∈ auxiliaryGuards) :
    ExcludesCube counterexampleCNF cube := by
  change cube ∈ sharedPrefixGuards ++ individualGuards at h
  rcases List.mem_append.mp h with hp | hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact GreenHitting.F6Prefix18.allFortySix ⟨i, List.mem_range.mp hi⟩
  · simp only [individualGuards, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact F6CatalogueCanonical.exclude1265
    · exact F6CatalogueCanonical.exclude1343
    · exact F6CatalogueCanonical.exclude1403
    · exact F6CatalogueCanonical.exclude1404
    · exact F6CatalogueCanonical.exclude1405
    · exact F6CatalogueCanonical.exclude1454
    · exact F6CatalogueCanonical.exclude1463
    · exact F6CatalogueCanonical.exclude1534
    · exact F6CatalogueCanonical.exclude1543
    · exact F6CatalogueCanonical.exclude1608
    · exact F6CatalogueCanonical.exclude1609
    · exact F6CatalogueCanonical.exclude1670
    · exact F6CatalogueCanonical.exclude1726
    · exact F6CatalogueCanonical.exclude1727
    · exact F6CatalogueCanonical.exclude1774
    · exact frozen467
    · exact frozen468

def remainingAfter (base : List (List (Literal Nat))) : List (List (Literal Nat)) :=
  (historicalTree.guards []).filter (fun cube => decide (cube ∉ base ∧ cube ∉ auxiliaryGuards))

theorem unsat_of_remaining_after
    (base : List (List (Literal Nat)))
    (base_proved : ∀ cube ∈ base, ExcludesCube counterexampleCNF cube)
    (remaining : ∀ cube ∈ remainingAfter base, ExcludesCube counterexampleCNF cube) :
    counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨cube, ht, hm⟩ := historical_covers f
  by_cases hb : cube ∈ base
  · exact base_proved cube hb f hf hm
  by_cases ha : cube ∈ auxiliaryGuards
  · exact auxiliary_excludes cube ha f hf hm
  exact remaining cube (by simp [remainingAfter, ht, hb, ha]) f hf hm

end Green17Bridge.Historical.W117Auxiliary
#print axioms Green17Bridge.Historical.W117Auxiliary.auxiliary_excludes
#print axioms Green17Bridge.Historical.W117Auxiliary.unsat_of_remaining_after
