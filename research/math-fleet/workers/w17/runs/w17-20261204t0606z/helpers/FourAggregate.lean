import Mathlib
open scoped BigOperators
namespace MathFleetC5Energy

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def cross {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * g y else 0

noncomputable def onSet {V : Type} [DecidableEq V]
    (w : V → ℝ) (S : Finset V) : V → ℝ :=
  fun x => if x ∈ S then w x else 0

theorem cross_add_left {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G (fun x => f x + g x) h = cross G f h + cross G g h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then (f x + g x) * h y else 0) =
      (if G.Adj x y then f x * h y else 0) +
        (if G.Adj x y then g x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_add_right {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G f (fun x => g x + h x) = cross G f g + cross G f h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then f x * (g y + h y) else 0) =
      (if G.Adj x y then f x * g y else 0) +
        (if G.Adj x y then f x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_swap {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : cross G f g = cross G g f := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxy : G.Adj x y
  · rw [if_pos hxy, if_pos hxy.symm, mul_comm]
  · rw [if_neg hxy, if_neg (fun h => hxy h.symm)]

theorem cross_onSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : V → ℝ) (S T : Finset V) :
    cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, f x * (∑ y ∈ T, if G.Adj x y then g y else 0) := by
  classical
  have hout : cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, ∑ y : V,
        if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x hx hxs
    apply Finset.sum_eq_zero
    intro y hy
    simp only [onSet, if_neg hxs, zero_mul, ite_self]
  rw [hout]
  apply Finset.sum_congr rfl
  intro x hx
  have hin : (∑ y : V, if G.Adj x y then onSet f S x * onSet g T y else 0) =
      ∑ y ∈ T, if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y hy hyt
    simp only [onSet, if_neg hyt, mul_zero, ite_self]
  rw [hin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : G.Adj x y <;> simp [onSet, hx, hy, hxy]

end MathFleetC5Energy

namespace VegaSparseHalfCertificate
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Finite data for a mask with one bipartite component, one pivot-neighbor
class and one isolated filler class. Edges may be missing inside the allowed
bipartite component; containment is the only required graph condition. -/
structure FourAggregatePattern (G : SimpleGraph V) where
  mask : Finset V
  A : Finset V
  B : Finset V
  C : Finset V
  D : Finset V
  pivot : V
  partition : mask = A ∪ B ∪ C ∪ D
  disAB : Disjoint A B
  disAC : Disjoint A C
  disAD : Disjoint A D
  disBC : Disjoint B C
  disBD : Disjoint B D
  disCD : Disjoint C D
  pivot_not_mem : pivot ∉ mask
  inside : ∀ u ∈ mask, ∀ v ∈ mask, G.Adj u v →
    (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)
  pivot_neighbors : ∀ u ∈ mask, G.Adj pivot u → u ∈ C

noncomputable def setMass (w : V → ℝ) (S : Finset V) : ℝ := ∑ u ∈ S, w u

theorem sum_indicator_of_subset
    (I S : Finset V) (w : V → ℝ) (hSI : S ⊆ I) :
    (∑ u ∈ I, if u ∈ S then w u else 0) = ∑ u ∈ S, w u := by
  have hf : I.filter (fun u => u ∈ S) = S := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hSI h, h⟩⟩
  rw [← Finset.sum_filter, hf]

theorem rectangle_sum
    (I A B : Finset V) (w : V → ℝ) (hA : A ⊆ I) (hB : B ⊆ I) :
    (∑ u ∈ I, ∑ v ∈ I, if u ∈ A ∧ v ∈ B then w u*w v else 0) =
      setMass w A * setMass w B := by
  calc
    (∑ u ∈ I, ∑ v ∈ I, if u ∈ A ∧ v ∈ B then w u*w v else 0) =
        (∑ u ∈ I, if u ∈ A then w u else 0) *
          (∑ v ∈ I, if v ∈ B then w v else 0) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hAu : u ∈ A <;> by_cases hBv : v ∈ B <;> simp [hAu, hBv]
    _ = setMass w A * setMass w B := by
      rw [sum_indicator_of_subset I A w hA, sum_indicator_of_subset I B w hB]
      rfl

/-- The exact contribution of a full mask and one fractional pivot. -/
theorem mask_energy_split
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (I : Finset V) (j : V) (r : ℝ) (hj : j ∉ I) :
    (∑ u : V, ∑ v : V, if G.Adj u v then
      (if u ∈ I then w u else if u = j then r else 0) *
      (if v ∈ I then w v else if v = j then r else 0) else 0) =
      (∑ u ∈ I, w u * (∑ v ∈ I, if G.Adj u v then w v else 0)) +
        2*r*(∑ v ∈ I, if G.Adj j v then w v else 0) := by
  classical
  let f := MathFleetC5Energy.onSet w I
  let p := MathFleetC5Energy.onSet (fun _ : V => r) ({j} : Finset V)
  have hsplit :
      (fun u => if u ∈ I then w u else if u = j then r else 0) =
        (fun u => f u+p u) := by
    funext u
    by_cases hu : u ∈ I
    · have huj : u ≠ j := fun h => hj (h ▸ hu)
      simp [f, p, MathFleetC5Energy.onSet, hu, huj]
    · by_cases huj : u = j
      · subst u
        simp [f, p, MathFleetC5Energy.onSet, hj]
      · simp [f, p, MathFleetC5Energy.onSet, hu, huj]
  have hff := MathFleetC5Energy.cross_onSet G w w I I
  change MathFleetC5Energy.cross G f f =
    (∑ u ∈ I, w u * (∑ v ∈ I, if G.Adj u v then w v else 0)) at hff
  have hpf := MathFleetC5Energy.cross_onSet G (fun _ : V => r) w ({j} : Finset V) I
  change MathFleetC5Energy.cross G p f =
    (∑ u ∈ ({j} : Finset V), r * (∑ v ∈ I, if G.Adj u v then w v else 0)) at hpf
  rw [Finset.sum_singleton] at hpf
  have hpp : MathFleetC5Energy.cross G p p = 0 := by
    have h := MathFleetC5Energy.cross_onSet G (fun _ : V => r)
      (fun _ : V => r) ({j} : Finset V) ({j} : Finset V)
    change MathFleetC5Energy.cross G p p = _ at h
    rw [h]
    simp [G.loopless.irrefl]
  have hfp := MathFleetC5Energy.cross_swap G f p
  change MathFleetC5Energy.cross G
    (fun u => if u ∈ I then w u else if u = j then r else 0)
    (fun u => if u ∈ I then w u else if u = j then r else 0) = _
  rw [hsplit]
  simp only [MathFleetC5Energy.cross_add_left, MathFleetC5Energy.cross_add_right]
  rw [hff, hfp, hpf, hpp]
  ring

theorem internal_bipartite_bound
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u)
    (I A B : Finset V) (hA : A ⊆ I) (hB : B ⊆ I)
    (hinside : ∀ u ∈ I, ∀ v ∈ I, G.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    (∑ u ∈ I, w u * (∑ v ∈ I, if G.Adj u v then w v else 0)) ≤
      2*setMass w A*setMass w B := by
  have hp (u : V) (hu : u ∈ I) (v : V) (hv : v ∈ I) :
      (if G.Adj u v then w u*w v else 0) ≤
        (if u ∈ A ∧ v ∈ B then w u*w v else 0) +
        (if u ∈ B ∧ v ∈ A then w u*w v else 0) := by
    have hn : 0 ≤ w u*w v := mul_nonneg (hw u) (hw v)
    by_cases hr : G.Adj u v
    · rcases hinside u hu v hv hr with hAB | hBA
      · simp only [if_pos hr, if_pos hAB]
        have h : 0 ≤ (if u ∈ B ∧ v ∈ A then w u*w v else 0) := by
          split_ifs <;> linarith only [hn]
        linarith only [h]
      · simp only [if_pos hr, if_pos hBA]
        have h : 0 ≤ (if u ∈ A ∧ v ∈ B then w u*w v else 0) := by
          split_ifs <;> linarith only [hn]
        linarith only [h]
    · simp only [if_neg hr]
      apply add_nonneg <;> split_ifs <;> linarith only [hn]
  have hs :=
    Finset.sum_le_sum (fun u (hu : u ∈ I) =>
      Finset.sum_le_sum (fun v (hv : v ∈ I) => hp u hu v hv))
  simp only [Finset.sum_add_distrib] at hs
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  calc
    (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then w u*w v else 0) ≤
        (∑ u ∈ I, ∑ v ∈ I, if u ∈ A ∧ v ∈ B then w u*w v else 0) +
        (∑ u ∈ I, ∑ v ∈ I, if u ∈ B ∧ v ∈ A then w u*w v else 0) := hs
    _ = setMass w A*setMass w B + setMass w B*setMass w A := by
      rw [rectangle_sum I A B w hA hB, rectangle_sum I B A w hB hA]
    _ = 2*setMass w A*setMass w B := by ring

theorem pivot_neighbor_bound
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u)
    (I C : Finset V) (j : V) (hC : C ⊆ I)
    (hneighbors : ∀ u ∈ I, G.Adj j u → u ∈ C) :
    (∑ u ∈ I, if G.Adj j u then w u else 0) ≤ setMass w C := by
  calc
    (∑ u ∈ I, if G.Adj j u then w u else 0) ≤
        ∑ u ∈ I, if u ∈ C then w u else 0 := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases hR : G.Adj j u
      · simp [hR, hneighbors u hu hR]
      · simp only [if_neg hR]
        split_ifs <;> simp_all
    _ = setMass w C := sum_indicator_of_subset I C w hC

theorem pattern_mass_partition
    (G : SimpleGraph V) (P : FourAggregatePattern G) (w : V → ℝ) :
    setMass w P.mask = setMass w P.A+setMass w P.B+
      setMass w P.C+setMass w P.D := by
  have hABC : Disjoint (P.A ∪ P.B) P.C := by
    apply Finset.disjoint_left.mpr
    intro u hu hC
    rcases Finset.mem_union.mp hu with hA | hB
    · exact Finset.disjoint_left.mp P.disAC hA hC
    · exact Finset.disjoint_left.mp P.disBC hB hC
  have hABCD : Disjoint (P.A ∪ P.B ∪ P.C) P.D := by
    apply Finset.disjoint_left.mpr
    intro u hu hD
    rcases Finset.mem_union.mp hu with hAB | hC
    · rcases Finset.mem_union.mp hAB with hA | hB
      · exact Finset.disjoint_left.mp P.disAD hA hD
      · exact Finset.disjoint_left.mp P.disBD hB hD
    · exact Finset.disjoint_left.mp P.disCD hC hD
  unfold setMass
  rw [P.partition, Finset.sum_union hABCD, Finset.sum_union hABC,
    Finset.sum_union P.disAB]

/-- The reusable graph-to-scalar inequality for every finite pattern record. -/
theorem pattern_energy_bound
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FourAggregatePattern G) (w : V → ℝ) (r : ℝ)
    (hw : ∀ u, 0 ≤ w u) (hr : 0 ≤ r) :
    (∑ u : V, ∑ v : V, if G.Adj u v then
      (if u ∈ P.mask then w u else if u = P.pivot then r else 0) *
      (if v ∈ P.mask then w v else if v = P.pivot then r else 0) else 0) ≤
      2*setMass w P.A*setMass w P.B+2*setMass w P.C*r := by
  have hA : P.A ⊆ P.mask := by
    intro u hu
    rw [P.partition]
    simp [hu]
  have hB : P.B ⊆ P.mask := by
    intro u hu
    rw [P.partition]
    simp [hu]
  have hC : P.C ⊆ P.mask := by
    intro u hu
    rw [P.partition]
    simp [hu]
  rw [mask_energy_split G w P.mask P.pivot r P.pivot_not_mem]
  have hi := internal_bipartite_bound G w hw P.mask P.A P.B hA hB P.inside
  have hc := pivot_neighbor_bound G w hw P.mask P.C P.pivot hC P.pivot_neighbors
  have hmul := mul_le_mul_of_nonneg_left hc (by linarith only [hr] : 0 ≤ 2*r)
  nlinarith only [hi, hmul]

/-- Every proved scalar region immediately gives an exact ordinary mask and
pivot; no second graph expansion is required for a new pattern record. -/
theorem pattern_sparse_mask
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FourAggregatePattern G) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u)
    (hmass : setMass w P.mask ≤ (1 : ℝ)/2)
    (hcapacity : (1 : ℝ)/2-setMass w P.mask ≤ w P.pivot)
    (hcost :
      2*setMass w P.A*setMass w P.B+
      2*setMass w P.C*((1 : ℝ)/2-
        (setMass w P.A+setMass w P.B+setMass w P.C+setMass w P.D)) ≤ (1 : ℝ)/25) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ u ∈ I, w u) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ u ∈ I, w u) ≤ w j ∧
      25*(∑ u : V, ∑ v : V, if G.Adj u v then
        (if u ∈ I then w u else if u = j then (1 : ℝ)/2-(∑ x ∈ I, w x) else 0) *
        (if v ∈ I then w v else if v = j then (1 : ℝ)/2-(∑ x ∈ I, w x) else 0)
        else 0) ≤ 1 := by
  have hr : 0 ≤ (1 : ℝ)/2-setMass w P.mask := by linarith only [hmass]
  have he := pattern_energy_bound G P w ((1 : ℝ)/2-setMass w P.mask) hw hr
  have hpartition := pattern_mass_partition G P w
  rw [hpartition] at he
  refine ⟨P.mask, P.pivot, P.pivot_not_mem, hmass, hcapacity, ?_⟩
  have hbound :
      (∑ u : V, ∑ v : V, if G.Adj u v then
        (if u ∈ P.mask then w u else if u = P.pivot then
          (1 : ℝ)/2-setMass w P.mask else 0) *
        (if v ∈ P.mask then w v else if v = P.pivot then
          (1 : ℝ)/2-setMass w P.mask else 0) else 0) ≤ (1 : ℝ)/25 := by
    rw [hpartition]
    exact le_trans he hcost
  change 25*(∑ u : V, ∑ v : V, if G.Adj u v then
      (if u ∈ P.mask then w u else if u = P.pivot then
        (1 : ℝ)/2-setMass w P.mask else 0) *
      (if v ∈ P.mask then w v else if v = P.pivot then
        (1 : ℝ)/2-setMass w P.mask else 0) else 0) ≤ 1
  linarith only [hbound]

end VegaSparseHalfCertificate
