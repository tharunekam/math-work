import lemmas.FreeComponentF2f3.Supply
import lemmas.FreeComponentF2f3.Ambient

/-
An actual zero repeated-prime charge component of an arbitrary unitary-perfect integer.
The original canonical predicate, its R1 balance, W154's unique-supplier argument, and
788f's forest type are unchanged. This constructor supplies physical inputs for the
separately owned normalization and dyadic mass proofs. It does not assert that a free
component exists for any prescribed cyclotomic divisor.
Session sess-20261211-2242-f2f3.
-/

namespace FreeComponentF2f3

open Erdos1052.SplitForestDyadic

/-- The existing ordinary-forest type, constructed directly from the original predicate
and zero charge expressed through actual repeated-prime divisibility. -/
noncomputable def actualForest {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    OrdinaryForest successorBin (fun _ => 0) :=
  component successorBin (ordinaryPrimes n) (roots C) children
    (ordinaryPrimes_nodup n) (roots_mem h even binary free)
    (fun _ hp _ hq => children_mem h free hp hq)
    (incidence_nodup h even binary free)
    (fun p _ => children_factorization p)
    (fun _ hp => vertices_positive hp)
    (fun _ hp => vertices_binary_positive hp)

theorem actualForest_vertices {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    (actualForest h even binary free).vertices = vertices n C := rfl

theorem actualForest_roots {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    (actualForest h even binary free).roots = roots C := rfl

theorem actualForest_children {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    (actualForest h even binary free).children = children := rfl

theorem actualForest_nodup {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    (actualForest h even binary free).vertices.Nodup := vertices_nodup n C

theorem actualForest_roots_prod {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    (actualForest h even binary free).roots.prod = C := by
  have nonzero : C ≠ 0 := by
    intro zero
    rw [zero] at binary
    simpa using binary
  exact roots_prod nonzero

theorem actualForest_prod_dvd {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    (actualForest h even binary free).vertices.prod ∣ n :=
  ordinary_list_prod_dvd h (vertices_nodup n C) (fun _ hp => vertices_ordinary hp)

theorem actualForest_euler_cap {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    eulerNum (actualForest h even binary free).vertices <
      2 * (actualForest h even binary free).vertices.prod :=
  ordinary_list_euler_cap h even (vertices_nodup n C) (fun _ hp => vertices_ordinary hp)

/-- The complete physical adapter. The divisor and all reached odd successor factors
are obtained from `n`; no supplier permutation or numerical mass estimate is assumed. -/
theorem actual_free_component {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    ∃ F : OrdinaryForest successorBin (fun _ => 0),
      F.vertices = vertices n C ∧ F.roots = C.primeFactorsList ∧ F.children = children ∧
      F.vertices.Nodup ∧ F.roots.prod = C ∧ F.vertices.prod ∣ n ∧
      eulerNum F.vertices < 2 * F.vertices.prod :=
  ⟨actualForest h even binary free, rfl, rfl, rfl, actualForest_nodup h even binary free,
    actualForest_roots_prod h even binary free, actualForest_prod_dvd h even binary free,
    actualForest_euler_cap h even binary free⟩

end FreeComponentF2f3
