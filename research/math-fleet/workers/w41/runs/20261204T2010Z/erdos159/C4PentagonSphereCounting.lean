import C4PentagonSphereGeometry

/-! Restricted minimum degree and independent second spheres in graphs of girth at least six. -/

namespace Erdos159Research

open Finset SimpleGraph

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Every vertex in the restricted second sphere lies in the original set. -/
theorem secondNeighborSphere_subset (S : Finset V) (v : V) :
    secondNeighborSphere G S v ⊆ S := by
  intro x hx
  obtain ⟨u, _, hxu⟩ := (mem_secondNeighborSphere G).mp hx
  exact neighborsInFinset_subset G S u ((mem_secondNeighborBranch G).mp hxu).2

/-- Distinct first neighbors contribute disjoint branches of at least `d - 1` vertices. -/
theorem minimum_degree_mul_pred_le_secondNeighborSphere_card
    (S : Finset V) (d : ℕ) (v : V) (hv : v ∈ S)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hdegree : ∀ u ∈ S, d ≤ (neighborsInFinset G S u).card) :
    d * (d - 1) ≤ (secondNeighborSphere G S v).card := by
  classical
  have hbranch (u : V) (hu : u ∈ neighborsInFinset G S v) :
      d - 1 ≤ (secondNeighborBranch G S v u).card := by
    have hu' := (mem_neighborsInFinset G).mp hu
    have hvu : v ∈ neighborsInFinset G S u :=
      (mem_neighborsInFinset G).mpr ⟨hv, hu'.2.symm⟩
    have hdegreeu := hdegree u hu'.1
    have herase := Finset.card_erase_add_one hvu
    change d - 1 ≤ ((neighborsInFinset G S u).erase v).card
    omega
  calc
    d * (d - 1) ≤ (neighborsInFinset G S v).card * (d - 1) :=
      Nat.mul_le_mul_right _ (hdegree v hv)
    _ = ∑ _u ∈ neighborsInFinset G S v, (d - 1) := by simp
    _ ≤ ∑ u ∈ neighborsInFinset G S v, (secondNeighborBranch G S v u).card :=
      Finset.sum_le_sum hbranch
    _ = (secondNeighborSphere G S v).card := by
      change _ = ((neighborsInFinset G S v).biUnion (secondNeighborBranch G S v)).card
      exact (Finset.card_biUnion (secondNeighborBranches_pairwiseDisjoint G S v h4)).symm

/-- An upper bound on all independent subsets of `S` bounds its minimum degree. -/
theorem minimum_degree_mul_pred_le_independence_bound
    (S : Finset V) (d a : ℕ) (v : V) (hv : v ∈ S)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G)
    (hdegree : ∀ u ∈ S, d ≤ (neighborsInFinset G S u).card)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    d * (d - 1) ≤ a := by
  exact (minimum_degree_mul_pred_le_secondNeighborSphere_card G S d v hv h4 hdegree).trans
    (hα _ (secondNeighborSphere_subset G S v) (secondNeighborSphere_independent G S v h3 h4 h5))

/-- Every nonempty restricted vertex set contains a vertex of degree at most `√a + 1`. -/
theorem exists_low_degree_of_no_three_four_five_cycles
    (S : Finset V) (a : ℕ) (hS : S.Nonempty)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    ∃ v ∈ S, (neighborsInFinset G S v).card ≤ Nat.sqrt a + 1 := by
  classical
  by_contra h
  have hdegree (u : V) (hu : u ∈ S) :
      Nat.sqrt a + 2 ≤ (neighborsInFinset G S u).card := by
    have hnot : ¬ (neighborsInFinset G S u).card ≤ Nat.sqrt a + 1 :=
      fun hle => h ⟨u, hu, hle⟩
    omega
  obtain ⟨v, hv⟩ := hS
  have hsize := minimum_degree_mul_pred_le_independence_bound G S (Nat.sqrt a + 2) a v hv
    h3 h4 h5 hdegree hα
  have hpred : Nat.sqrt a + 2 - 1 = Nat.sqrt a + 1 := by omega
  rw [hpred] at hsize
  have hsquare : a < (Nat.sqrt a + 1) * (Nat.sqrt a + 1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt a))
  have hle := Nat.mul_le_mul_right (Nat.sqrt a + 1)
    (Nat.le_succ (Nat.sqrt a + 1))
  exact (Nat.not_lt_of_ge (hle.trans hsize)) hsquare

end Erdos159Research
