import Mathlib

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
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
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

namespace VegaSparseHalfCertificate

/-- A monotone region for the cost of a half supported on a bipartite component,
an isolated pivot-neighbor class, and an isolated filler class. -/
theorem two_component_cost_le
    (a b c d a₀ b₀ c₀ d₀ : ℝ)
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
    (hc₀ : 0 ≤ c₀) (hbc : b₀ ≤ c₀) (hac : a ≤ c)
    (hcrit : (1 : ℝ) / 2 ≤ a₀ + b₀ + 2 * c₀ + d₀) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀)) := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hac
  have hcb : 0 ≤ c - b₀ := sub_nonneg.mpr (le_trans hbc hc)
  have hcn : 0 ≤ c := le_trans hc₀ hc
  have hda : 0 ≤ a - a₀ := sub_nonneg.mpr ha
  have hdb : 0 ≤ b - b₀ := sub_nonneg.mpr hb
  have hdc : 0 ≤ c - c₀ := sub_nonneg.mpr hc
  have hdd : 0 ≤ d - d₀ := sub_nonneg.mpr hd
  have he : 0 ≤ a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2 :=
    sub_nonneg.mpr hcrit
  have hid :
      (2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀))) -
        (2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d))) =
      2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by ring
  have hnonneg :
      0 ≤ 2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by positivity
  linarith

theorem two_component_cost_le_23_625
    (a b c d : ℝ)
    (ha : (2 : ℝ) / 25 ≤ a) (hb : (2 : ℝ) / 25 ≤ b)
    (hc : (3 : ℝ) / 25 ≤ c) (hd : (3 : ℝ) / 25 ≤ d)
    (hac : a ≤ c) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      (23 : ℝ) / 625 := by
  calc
    _ ≤ 2 * ((2 : ℝ) / 25) * ((2 : ℝ) / 25) +
        2 * ((3 : ℝ) / 25) *
          ((1 : ℝ) / 2 -
            ((2 : ℝ) / 25 + (2 : ℝ) / 25 + (3 : ℝ) / 25 + (3 : ℝ) / 25)) :=
      two_component_cost_le a b c d _ _ _ _ ha hb hc hd
        (by norm_num) (by norm_num) hac (by norm_num)
    _ = _ := by norm_num

end VegaSparseHalfCertificate


namespace VegaSparseHalfCertificate

/-- Linear elimination of the two independently clipped lower thresholds. -/
theorem clipped_pair_threshold_le
    (a b t : ℝ)
    (ht : (1 : ℝ)/10 ≤ t)
    (hat : (3 : ℝ)/10 ≤ a+2*t)
    (hbt : (3 : ℝ)/10 ≤ b+2*t)
    (habt : (2 : ℝ)/5 ≤ a+b+2*t) :
    (1 : ℝ)/5 - (min a ((1 : ℝ)/10) + min b ((1 : ℝ)/10))/2 ≤ t := by
  by_cases ha : a ≤ (1 : ℝ)/10
  · by_cases hb : b ≤ (1 : ℝ)/10
    · rw [min_eq_left ha, min_eq_left hb]
      linarith only [habt]
    · have hb' : (1 : ℝ)/10 ≤ b := le_of_lt (lt_of_not_ge hb)
      rw [min_eq_left ha, min_eq_right hb']
      linarith only [hat]
  · have ha' : (1 : ℝ)/10 ≤ a := le_of_lt (lt_of_not_ge ha)
    by_cases hb : b ≤ (1 : ℝ)/10
    · rw [min_eq_right ha', min_eq_left hb]
      linarith only [hbt]
    · have hb' : (1 : ℝ)/10 ≤ b := le_of_lt (lt_of_not_ge hb)
      rw [min_eq_right ha', min_eq_right hb']
      linarith only [ht]

/-- A larger linear sufficient region obtained by clipping the first two
aggregate masses separately. It contains the symmetric-threshold continuum. -/
theorem two_component_cost_le_clipped_pair
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (1 : ℝ)/10 ≤ c) (hd : (1 : ℝ)/10 ≤ d)
    (hacross : (3 : ℝ)/10 ≤ a+2*c)
    (hbcross : (3 : ℝ)/10 ≤ b+2*c)
    (habc : (2 : ℝ)/5 ≤ a+b+2*c)
    (hadcross : (3 : ℝ)/10 ≤ a+2*d)
    (hbdcross : (3 : ℝ)/10 ≤ b+2*d)
    (habd : (2 : ℝ)/5 ≤ a+b+2*d)
    (hac : a ≤ c) :
    2*a*b + 2*c*((1 : ℝ)/2-(a+b+c+d)) ≤ (1 : ℝ)/25 := by
  let x : ℝ := min a ((1 : ℝ)/10)
  let y : ℝ := min b ((1 : ℝ)/10)
  have hx0 : 0 ≤ x := le_min ha (by norm_num)
  have hy0 : 0 ≤ y := le_min hb (by norm_num)
  have hxa : x ≤ a := min_le_left _ _
  have hyb : y ≤ b := min_le_left _ _
  have hx10 : x ≤ (1 : ℝ)/10 := min_le_right _ _
  have hy10 : y ≤ (1 : ℝ)/10 := min_le_right _ _
  have hxc : (1 : ℝ)/5-(x+y)/2 ≤ c :=
    clipped_pair_threshold_le a b c hc hacross hbcross habc
  have hxd : (1 : ℝ)/5-(x+y)/2 ≤ d :=
    clipped_pair_threshold_le a b d hd hadcross hbdcross habd
  have hbase : 0 ≤ (1 : ℝ)/5-(x+y)/2 := by
    linarith only [hx10, hy10]
  have horder : y ≤ (1 : ℝ)/5-(x+y)/2 := by
    linarith only [hx10, hy10]
  have hcrit : (1 : ℝ)/2 ≤
      x+y+2*((1 : ℝ)/5-(x+y)/2)+((1 : ℝ)/5-(x+y)/2) := by
    linarith only [hx10, hy10]
  have hmono := two_component_cost_le a b c d
    x y ((1 : ℝ)/5-(x+y)/2) ((1 : ℝ)/5-(x+y)/2)
    hxa hyb hxc hxd hbase horder hac hcrit
  have hgapx : 0 ≤ x*((1 : ℝ)/10-y) :=
    mul_nonneg hx0 (sub_nonneg.mpr hy10)
  have hgapy : 0 ≤ y*((1 : ℝ)/10-x) :=
    mul_nonneg hy0 (sub_nonneg.mpr hx10)
  nlinarith only [hmono, hgapx, hgapy]

end VegaSparseHalfCertificate


namespace VegaSparseHalfCertificate

/-- The two bipartite shores are interchangeable, so the oriented clipped
certificate applies whenever their smaller mass is at most the pivot-neighbor
mass. This is the exact orientation-deduplicated search interface. -/
theorem two_component_cost_le_clipped_pair_min
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (1 : ℝ)/10 ≤ c) (hd : (1 : ℝ)/10 ≤ d)
    (hacross : (3 : ℝ)/10 ≤ a+2*c)
    (hbcross : (3 : ℝ)/10 ≤ b+2*c)
    (habc : (2 : ℝ)/5 ≤ a+b+2*c)
    (hadcross : (3 : ℝ)/10 ≤ a+2*d)
    (hbdcross : (3 : ℝ)/10 ≤ b+2*d)
    (habd : (2 : ℝ)/5 ≤ a+b+2*d)
    (hmin : min a b ≤ c) :
    2*a*b + 2*c*((1 : ℝ)/2-(a+b+c+d)) ≤ (1 : ℝ)/25 := by
  rcases le_total a b with hab | hba
  · have hac : a ≤ c := by simpa only [min_eq_left hab] using hmin
    exact two_component_cost_le_clipped_pair a b c d ha hb hc hd
      hacross hbcross habc hadcross hbdcross habd hac
  · have hbc : b ≤ c := by simpa only [min_eq_right hba] using hmin
    have h := two_component_cost_le_clipped_pair b a c d hb ha hc hd
      hbcross hacross (by linarith only [habc])
      hbdcross hadcross (by linarith only [habd]) hbc
    nlinarith only [h]

end VegaSparseHalfCertificate

namespace VegaSparseHalfCertificate

/-- A subconvex combination of two points in the squared-radius 2/25 disk
stays in that disk. The unused coefficient belongs to the origin. -/
theorem triangle_norm_le
    (x₁ y₁ x₂ y₂ lam mu : ℝ)
    (h₁ : x₁^2 + y₁^2 ≤ (2 : ℝ)/25)
    (h₂ : x₂^2 + y₂^2 ≤ (2 : ℝ)/25)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hsum : lam+mu ≤ 1) :
    (lam*x₁+mu*x₂)^2 + (lam*y₁+mu*y₂)^2 ≤ (2 : ℝ)/25 := by
  have hrem : 0 ≤ 1-lam-mu := by linarith only [hsum]
  have hid :
      lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) -
        ((lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2) =
      lam*mu*((x₁-x₂)^2+(y₁-y₂)^2) +
        lam*(1-lam-mu)*(x₁^2+y₁^2) +
        mu*(1-lam-mu)*(x₂^2+y₂^2) := by ring
  have hnonneg :
      0 ≤ lam*mu*((x₁-x₂)^2+(y₁-y₂)^2) +
        lam*(1-lam-mu)*(x₁^2+y₁^2) +
        mu*(1-lam-mu)*(x₂^2+y₂^2) := by positivity
  have hjensen :
      (lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2 ≤
        lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) := by
    apply sub_nonneg.mp
    rw [hid]
    exact hnonneg
  calc
    (lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2 ≤
        lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) := hjensen
    _ ≤ lam*((2 : ℝ)/25)+mu*((2 : ℝ)/25) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hlam)
        (mul_le_mul_of_nonneg_left h₂ hmu)
    _ ≤ (2 : ℝ)/25 := by linarith only [hsum]

/-- Three linear inequalities describe the triangle spanned by two
positively oriented endpoint vectors and the origin. -/
theorem triangle_norm_le_of_linear
    (x₁ y₁ x₂ y₂ u v : ℝ)
    (hdet : 0 < x₁*y₂-x₂*y₁)
    (h₁ : x₁^2+y₁^2 ≤ (2 : ℝ)/25)
    (h₂ : x₂^2+y₂^2 ≤ (2 : ℝ)/25)
    (hleft : 0 ≤ u*y₂-v*x₂)
    (hright : 0 ≤ v*x₁-u*y₁)
    (hfacet : (y₂-y₁)*u+(x₁-x₂)*v ≤ x₁*y₂-x₂*y₁) :
    u^2+v^2 ≤ (2 : ℝ)/25 := by
  let lam : ℝ := (u*y₂-v*x₂)/(x₁*y₂-x₂*y₁)
  let mu : ℝ := (v*x₁-u*y₁)/(x₁*y₂-x₂*y₁)
  have hlam : 0 ≤ lam := div_nonneg hleft (le_of_lt hdet)
  have hmu : 0 ≤ mu := div_nonneg hright (le_of_lt hdet)
  have hsum : lam+mu ≤ 1 := by
    dsimp only [lam, mu]
    rw [← add_div]
    apply (div_le_iff₀ hdet).mpr
    nlinarith only [hfacet]
  have hlamdet : lam*(x₁*y₂-x₂*y₁) = u*y₂-v*x₂ :=
    div_mul_cancel₀ _ (ne_of_gt hdet)
  have hmudet : mu*(x₁*y₂-x₂*y₁) = v*x₁-u*y₁ :=
    div_mul_cancel₀ _ (ne_of_gt hdet)
  have hu : lam*x₁+mu*x₂ = u := by
    apply mul_right_cancel₀ (ne_of_gt hdet)
    calc
      (lam*x₁+mu*x₂)*(x₁*y₂-x₂*y₁) =
          (lam*(x₁*y₂-x₂*y₁))*x₁+(mu*(x₁*y₂-x₂*y₁))*x₂ := by ring
      _ = (u*y₂-v*x₂)*x₁+(v*x₁-u*y₁)*x₂ := by rw [hlamdet, hmudet]
      _ = u*(x₁*y₂-x₂*y₁) := by ring
  have hv : lam*y₁+mu*y₂ = v := by
    apply mul_right_cancel₀ (ne_of_gt hdet)
    calc
      (lam*y₁+mu*y₂)*(x₁*y₂-x₂*y₁) =
          (lam*(x₁*y₂-x₂*y₁))*y₁+(mu*(x₁*y₂-x₂*y₁))*y₂ := by ring
      _ = (u*y₂-v*x₂)*y₁+(v*x₁-u*y₁)*y₂ := by rw [hlamdet, hmudet]
      _ = v*(x₁*y₂-x₂*y₁) := by ring
  have h := triangle_norm_le x₁ y₁ x₂ y₂ lam mu h₁ h₂ hlam hmu hsum
  simpa only [hu, hv] using h

/-- A finite sequence starting nonnegative and ending nonpositive has an
adjacent weak sign transition. No monotonicity is required. -/
theorem exists_adjacent_sign_change (f : ℕ → ℝ) :
    ∀ n : ℕ, 0 ≤ f 0 → f (n+1) ≤ 0 →
      ∃ k : ℕ, k ≤ n ∧ 0 ≤ f k ∧ f (k+1) ≤ 0 := by
  intro n
  induction n with
  | zero =>
      intro hstart hend
      exact ⟨0, le_rfl, hstart, hend⟩
  | succ n ih =>
      intro hstart hend
      by_cases hmid : f (n+1) ≤ 0
      · obtain ⟨k, hk, hkpos, hknext⟩ := ih hstart hmid
        exact ⟨k, Nat.le_trans hk (Nat.le_succ n), hkpos, hknext⟩
      · exact ⟨n+1, le_rfl, le_of_lt (lt_of_not_ge hmid), hend⟩

/-- An exact rational inscribed polygon certificate. The vertex list starts
on the nonnegative horizontal axis and ends on the nonnegative vertical axis.
Only consecutive determinants and endpoint norm bounds are required. -/
theorem polygon_norm_le
    (p q : ℕ → ℝ) (n : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpfirst : 0 ≤ p 0) (hqfirst : q 0 = 0)
    (hplast : p (n+1) = 0) (hqlast : 0 ≤ q (n+1))
    (hnorm : ∀ k : ℕ, k ≤ n+1 → (p k)^2+(q k)^2 ≤ (2 : ℝ)/25)
    (hdet : ∀ k : ℕ, k ≤ n →
      0 < p k*q (k+1)-p (k+1)*q k)
    (hfacet : ∀ k : ℕ, k ≤ n →
      (q (k+1)-q k)*u+(p k-p (k+1))*v ≤
        p k*q (k+1)-p (k+1)*q k) :
    u^2+v^2 ≤ (2 : ℝ)/25 := by
  let f : ℕ → ℝ := fun k => v*p k-u*q k
  have hstart : 0 ≤ f 0 := by
    dsimp only [f]
    rw [hqfirst]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg hv hpfirst
  have hend : f (n+1) ≤ 0 := by
    dsimp only [f]
    rw [hplast]
    simp only [mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hu hqlast)
  obtain ⟨k, hk, hkpos, hknext⟩ :=
    exists_adjacent_sign_change f n hstart hend
  apply triangle_norm_le_of_linear (p k) (q k) (p (k+1)) (q (k+1)) u v
    (hdet k hk)
    (hnorm k (Nat.le_trans hk (Nat.le_succ n)))
    (hnorm (k+1) (Nat.add_le_add_right hk 1))
  · change v*p (k+1)-u*q (k+1) ≤ 0 at hknext
    linarith only [hknext]
  · exact hkpos
  · exact hfacet k hk

/-- AM--GM converts the endpoint-pair disk bound to the two-component
ordered energy bound. No sign assumptions are needed for this algebra step. -/
theorem two_component_cost_le_of_pair_norm
    (a b c r : ℝ)
    (hnorm : (a+b)^2+(c+r)^2 ≤ (2 : ℝ)/25) :
    2*a*b+2*c*r ≤ (1 : ℝ)/25 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (c-r)]

/-- Direct cost interface for a supplied polygon and linear facet guards. -/
theorem two_component_cost_le_polygon
    (p q : ℕ → ℝ) (n : ℕ) (a b c r : ℝ)
    (hab : 0 ≤ a+b) (hcr : 0 ≤ c+r)
    (hpfirst : 0 ≤ p 0) (hqfirst : q 0 = 0)
    (hplast : p (n+1) = 0) (hqlast : 0 ≤ q (n+1))
    (hnorm : ∀ k : ℕ, k ≤ n+1 → (p k)^2+(q k)^2 ≤ (2 : ℝ)/25)
    (hdet : ∀ k : ℕ, k ≤ n →
      0 < p k*q (k+1)-p (k+1)*q k)
    (hfacet : ∀ k : ℕ, k ≤ n →
      (q (k+1)-q k)*(a+b)+(p k-p (k+1))*(c+r) ≤
        p k*q (k+1)-p (k+1)*q k) :
    2*a*b+2*c*r ≤ (1 : ℝ)/25 := by
  apply two_component_cost_le_of_pair_norm
  exact polygon_norm_le p q n (a+b) (c+r) hab hcr
    hpfirst hqfirst hplast hqlast hnorm hdet hfacet

end VegaSparseHalfCertificate

namespace VegaSparseHalfCertificate

namespace Disk8

/-- Rational circle vertices, radius 7071/25000, at parameters k/8. -/
noncomputable def p : ℕ → ℝ
  | 0 => (7071 : ℝ) / 25000
  | 1 => (445473 : ℝ) / 1625000
  | 2 => (21213 : ℝ) / 85000
  | 3 => (77781 : ℝ) / 365000
  | 4 => (21213 : ℝ) / 125000
  | 5 => (275769 : ℝ) / 2225000
  | 6 => (49497 : ℝ) / 625000
  | 7 => (21213 : ℝ) / 565000
  | 8 => 0
  | _ => 0

noncomputable def q : ℕ → ℝ
  | 0 => 0
  | 1 => (14142 : ℝ) / 203125
  | 2 => (7071 : ℝ) / 53125
  | 3 => (42426 : ℝ) / 228125
  | 4 => (7071 : ℝ) / 31250
  | 5 => (14142 : ℝ) / 55625
  | 6 => (21213 : ℝ) / 78125
  | 7 => (98994 : ℝ) / 353125
  | 8 => (7071 : ℝ) / 25000
  | _ => 0

/-- Exact normalized integer facet coefficients. -/
def A : ℕ → ℝ
  | 0 => 25000
  | 1 => 775000
  | 2 => 145000
  | 3 => 325000
  | 4 => 275000
  | 5 => 425000
  | 6 => 275000
  | 7 => 5000
  | _ => 0

def B : ℕ → ℝ
  | 0 => 3125
  | 1 => 300000
  | 2 => 100000
  | 3 => 350000
  | 4 => 450000
  | 5 => 1100000
  | 6 => 1300000
  | 7 => 75000
  | _ => 0

def C : ℕ → ℝ
  | 0 => 7071
  | 1 => 233343
  | 2 => 49497
  | 3 => 134349
  | 4 => 148491
  | 5 => 332337
  | 6 => 374763
  | 7 => 21213
  | _ => 0

/-- Positive exact multiplier from integer facets to determinant facets. -/
noncomputable def scale : ℕ → ℝ
  | 0 => (7071 : ℝ) / 2539062500
  | 1 => (7071 : ℝ) / 86328125000
  | 2 => (7071 : ℝ) / 19390625000
  | 3 => (7071 : ℝ) / 57031250000
  | 4 => (7071 : ℝ) / 69531250000
  | 5 => (7071 : ℝ) / 173828125000
  | 6 => (7071 : ℝ) / 220703125000
  | 7 => (7071 : ℝ) / 14125000000
  | _ => 0

/-- All normalized closed half-plane guards for the 8-facet polygon. -/
def Facets (u v : ℝ) : Prop :=
  ∀ k : ℕ, k < 8 → A k*u+B k*v ≤ C k

theorem vertex_norm (k : ℕ) (hk : k ≤ 8) :
    (p k)^2+(q k)^2 ≤ (2 : ℝ)/25 := by
  interval_cases k <;> norm_num [p, q]

theorem normalization (k : ℕ) (hk : k < 8) :
    0 < scale k ∧ 0 < C k ∧
      q (k+1)-q k = scale k*A k ∧
      p k-p (k+1) = scale k*B k ∧
      p k*q (k+1)-p (k+1)*q k = scale k*C k := by
  interval_cases k <;> norm_num [p, q, A, B, C, scale]

theorem raw_facet_of_facets (u v : ℝ) (h : Facets u v)
    (k : ℕ) (hk : k ≤ 7) :
    (q (k+1)-q k)*u+(p k-p (k+1))*v ≤
      p k*q (k+1)-p (k+1)*q k := by
  have hlt : k < 8 := by omega
  rcases normalization k hlt with ⟨hs, _, hx, hy, hz⟩
  rw [hx, hy, hz]
  calc
    (scale k*A k)*u+(scale k*B k)*v =
        scale k*(A k*u+B k*v) := by ring
    _ ≤ scale k*C k := mul_le_mul_of_nonneg_left (h k hlt) (le_of_lt hs)

theorem norm_of_facets (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Facets u v) : u^2+v^2 ≤ (2 : ℝ)/25 := by
  apply polygon_norm_le p q 7 u v hu hv
  · norm_num [p]
  · norm_num [q]
  · norm_num [p]
  · norm_num [q]
  · intro k hk
    exact vertex_norm k hk
  · intro k hk
    have hlt : k < 8 := by omega
    rcases normalization k hlt with ⟨hs, hC, _, _, hz⟩
    rw [hz]
    exact mul_pos hs hC
  · exact raw_facet_of_facets u v h

end Disk8


namespace Disk32

/-- Rational circle vertices, radius 7071/25000, at parameters k/32. -/
noncomputable def p : ℕ → ℝ
  | 0 => (7071 : ℝ) / 25000
  | 1 => (7233633 : ℝ) / 25625000
  | 2 => (360621 : ℝ) / 1285000
  | 3 => (1435413 : ℝ) / 5165000
  | 4 => (445473 : ℝ) / 1625000
  | 5 => (7063929 : ℝ) / 26225000
  | 6 => (1746537 : ℝ) / 6625000
  | 7 => (275769 : ℝ) / 1073000
  | 8 => (21213 : ℝ) / 85000
  | 9 => (6667953 : ℝ) / 27625000
  | 10 => (1633401 : ℝ) / 7025000
  | 11 => (6385113 : ℝ) / 28625000
  | 12 => (77781 : ℝ) / 365000
  | 13 => (1209141 : ℝ) / 5965000
  | 14 => (1463697 : ℝ) / 7625000
  | 15 => (5649729 : ℝ) / 31225000
  | 16 => (21213 : ℝ) / 125000
  | 17 => (1039437 : ℝ) / 6565000
  | 18 => (49497 : ℝ) / 337000
  | 19 => (4688073 : ℝ) / 34625000
  | 20 => (275769 : ℝ) / 2225000
  | 21 => (4122393 : ℝ) / 36625000
  | 22 => (190917 : ℝ) / 1885000
  | 23 => (700029 : ℝ) / 7765000
  | 24 => (49497 : ℝ) / 625000
  | 25 => (2821329 : ℝ) / 41225000
  | 26 => (615177 : ℝ) / 10625000
  | 27 => (417189 : ℝ) / 8765000
  | 28 => (21213 : ℝ) / 565000
  | 29 => (1293993 : ℝ) / 46625000
  | 30 => (219201 : ℝ) / 12025000
  | 31 => (445473 : ℝ) / 49625000
  | 32 => 0
  | _ => 0

noncomputable def q : ℕ → ℝ
  | 0 => 0
  | 1 => (56568 : ℝ) / 3203125
  | 2 => (28284 : ℝ) / 803125
  | 3 => (169704 : ℝ) / 3228125
  | 4 => (14142 : ℝ) / 203125
  | 5 => (56568 : ℝ) / 655625
  | 6 => (84852 : ℝ) / 828125
  | 7 => (395976 : ℝ) / 3353125
  | 8 => (7071 : ℝ) / 53125
  | 9 => (509112 : ℝ) / 3453125
  | 10 => (28284 : ℝ) / 175625
  | 11 => (622248 : ℝ) / 3578125
  | 12 => (42426 : ℝ) / 228125
  | 13 => (735384 : ℝ) / 3728125
  | 14 => (197988 : ℝ) / 953125
  | 15 => (169704 : ℝ) / 780625
  | 16 => (7071 : ℝ) / 31250
  | 17 => (961656 : ℝ) / 4103125
  | 18 => (254556 : ℝ) / 1053125
  | 19 => (1074792 : ℝ) / 4328125
  | 20 => (14142 : ℝ) / 55625
  | 21 => (1187928 : ℝ) / 4578125
  | 22 => (311124 : ℝ) / 1178125
  | 23 => (1301064 : ℝ) / 4853125
  | 24 => (21213 : ℝ) / 78125
  | 25 => (56568 : ℝ) / 206125
  | 26 => (367692 : ℝ) / 1328125
  | 27 => (1527336 : ℝ) / 5478125
  | 28 => (98994 : ℝ) / 353125
  | 29 => (1640472 : ℝ) / 5828125
  | 30 => (84852 : ℝ) / 300625
  | 31 => (1753608 : ℝ) / 6203125
  | 32 => (7071 : ℝ) / 25000
  | _ => 0

/-- Exact normalized integer facet coefficients. -/
def A : ℕ → ℝ
  | 0 => 100000
  | 1 => 12775000
  | 2 => 2545000
  | 3 => 6325000
  | 4 => 6275000
  | 5 => 12425000
  | 6 => 12275000
  | 7 => 605000
  | 8 => 2975000
  | 9 => 11675000
  | 10 => 11425000
  | 11 => 5575000
  | 12 => 1085000
  | 13 => 10525000
  | 14 => 10175000
  | 15 => 1225000
  | 16 => 1175000
  | 17 => 1795000
  | 18 => 8525000
  | 19 => 4025000
  | 20 => 3775000
  | 21 => 7025000
  | 22 => 1295000
  | 23 => 1475000
  | 24 => 1325000
  | 25 => 4675000
  | 26 => 4025000
  | 27 => 335000
  | 28 => 1325000
  | 29 => 1925000
  | 30 => 1175000
  | 31 => 25000
  | _ => 0

def B : ℕ → ℝ
  | 0 => 3125
  | 1 => 1200000
  | 2 => 400000
  | 3 => 1400000
  | 4 => 1800000
  | 5 => 4400000
  | 6 => 5200000
  | 7 => 300000
  | 8 => 1700000
  | 9 => 7600000
  | 10 => 8400000
  | 11 => 4600000
  | 12 => 1000000
  | 13 => 10800000
  | 14 => 11600000
  | 15 => 1550000
  | 16 => 1650000
  | 17 => 2800000
  | 18 => 14800000
  | 19 => 7800000
  | 20 => 8200000
  | 21 => 17200000
  | 22 => 3600000
  | 23 => 4700000
  | 24 => 4900000
  | 25 => 20400000
  | 26 => 21200000
  | 27 => 2200000
  | 28 => 11400000
  | 29 => 23600000
  | 30 => 24400000
  | 31 => 1575000
  | _ => 0

def C : ℕ → ℝ
  | 0 => 28284
  | 1 => 3627423
  | 2 => 728313
  | 3 => 1831389
  | 4 => 1845531
  | 5 => 3726417
  | 6 => 3768843
  | 7 => 190917
  | 8 => 968727
  | 9 => 3938547
  | 10 => 4009257
  | 11 => 2043519
  | 12 => 417189
  | 13 => 4263813
  | 14 => 4362807
  | 15 => 558609
  | 16 => 572751
  | 17 => 940443
  | 18 => 4829493
  | 19 => 2481921
  | 20 => 2552631
  | 21 => 5253753
  | 22 => 1081863
  | 23 => 1392987
  | 24 => 1435413
  | 25 => 5918427
  | 26 => 6102273
  | 27 => 629319
  | 28 => 3245589
  | 29 => 6696237
  | 30 => 6908367
  | 31 => 445473
  | _ => 0

/-- Positive exact multiplier from integer facets to determinant facets. -/
noncomputable def scale : ℕ → ℝ
  | 0 => (7071 : ℝ) / 40039062500
  | 1 => (7071 : ℝ) / 5145019531250
  | 2 => (7071 : ℝ) / 1037035156250
  | 3 => (7071 : ℝ) / 2622851562500
  | 4 => (7071 : ℝ) / 2663476562500
  | 5 => (7071 : ℝ) / 5429394531250
  | 6 => (7071 : ℝ) / 5553613281250
  | 7 => (7071 : ℝ) / 285015625000
  | 8 => (7071 : ℝ) / 1467578125000
  | 9 => (7071 : ℝ) / 6064550781250
  | 10 => (7071 : ℝ) / 6284082031250
  | 11 => (7071 : ℝ) / 3265039062500
  | 12 => (7071 : ℝ) / 680382812500
  | 13 => (7071 : ℝ) / 7106738281250
  | 14 => (7071 : ℝ) / 7440332031250
  | 15 => (7071 : ℝ) / 975781250000
  | 16 => (7071 : ℝ) / 1025781250000
  | 17 => (7071 : ℝ) / 1728441406250
  | 18 => (7071 : ℝ) / 9116113281250
  | 19 => (7071 : ℝ) / 4815039062500
  | 20 => (7071 : ℝ) / 5093164062500
  | 21 => (7071 : ℝ) / 10787207031250
  | 22 => (7071 : ℝ) / 2287035156250
  | 23 => (7071 : ℝ) / 3033203125000
  | 24 => (7071 : ℝ) / 3220703125000
  | 25 => (7071 : ℝ) / 13687988281250
  | 26 => (7071 : ℝ) / 14551269531250
  | 27 => (7071 : ℝ) / 1547570312500
  | 28 => (7071 : ℝ) / 8232226562500
  | 29 => (7071 : ℝ) / 17520800781250
  | 30 => (7071 : ℝ) / 18648144531250
  | 31 => (7071 : ℝ) / 1240625000000
  | _ => 0

/-- All normalized closed half-plane guards for the 32-facet polygon. -/
def Facets (u v : ℝ) : Prop :=
  ∀ k : ℕ, k < 32 → A k*u+B k*v ≤ C k

theorem vertex_norm (k : ℕ) (hk : k ≤ 32) :
    (p k)^2+(q k)^2 ≤ (2 : ℝ)/25 := by
  interval_cases k <;> norm_num [p, q]

theorem normalization (k : ℕ) (hk : k < 32) :
    0 < scale k ∧ 0 < C k ∧
      q (k+1)-q k = scale k*A k ∧
      p k-p (k+1) = scale k*B k ∧
      p k*q (k+1)-p (k+1)*q k = scale k*C k := by
  interval_cases k <;> norm_num [p, q, A, B, C, scale]

theorem raw_facet_of_facets (u v : ℝ) (h : Facets u v)
    (k : ℕ) (hk : k ≤ 31) :
    (q (k+1)-q k)*u+(p k-p (k+1))*v ≤
      p k*q (k+1)-p (k+1)*q k := by
  have hlt : k < 32 := by omega
  rcases normalization k hlt with ⟨hs, _, hx, hy, hz⟩
  rw [hx, hy, hz]
  calc
    (scale k*A k)*u+(scale k*B k)*v =
        scale k*(A k*u+B k*v) := by ring
    _ ≤ scale k*C k := mul_le_mul_of_nonneg_left (h k hlt) (le_of_lt hs)

theorem norm_of_facets (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Facets u v) : u^2+v^2 ≤ (2 : ℝ)/25 := by
  apply polygon_norm_le p q 31 u v hu hv
  · norm_num [p]
  · norm_num [q]
  · norm_num [p]
  · norm_num [q]
  · intro k hk
    exact vertex_norm k hk
  · intro k hk
    have hlt : k < 32 := by omega
    rcases normalization k hlt with ⟨hs, hC, _, _, hz⟩
    rw [hz]
    exact mul_pos hs hC
  · exact raw_facet_of_facets u v h

end Disk32

end VegaSparseHalfCertificate


namespace VegaSparseHalfCertificate
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exact mask-and-pivot output, in the normalization of the upstream target. -/
def OrdinaryHalf (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) : Prop :=
  ∃ (I : Finset V) (j : V), j ∉ I ∧
    (∑ u ∈ I, w u) ≤ (1 : ℝ)/2 ∧
    (1 : ℝ)/2-(∑ u ∈ I, w u) ≤ w j ∧
    25*(∑ u : V, ∑ v : V, if G.Adj u v then
      (if u ∈ I then w u else if u = j then (1 : ℝ)/2-(∑ x ∈ I, w x) else 0) *
      (if v ∈ I then w v else if v = j then (1 : ℝ)/2-(∑ x ∈ I, w x) else 0)
      else 0) ≤ 1

theorem setMass_nonneg (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (S : Finset V) :
    0 ≤ setMass w S :=
  Finset.sum_nonneg (fun u _ => hw u)

/-- The linear feasibility conditions for the specified full mask and pivot. -/
def PatternFeasible (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) : Prop :=
  setMass w P.mask ≤ (1 : ℝ)/2 ∧
    (1 : ℝ)/2-setMass w P.mask ≤ w P.pivot

/-- The exact orientation-deduplicated clipped-pair region used by the search. -/
def PatternClippedRegion (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) : Prop :=
  let a := setMass w P.A
  let b := setMass w P.B
  let c := setMass w P.C
  let d := setMass w P.D
  PatternFeasible G P w ∧
    (1 : ℝ)/10 ≤ c ∧ (1 : ℝ)/10 ≤ d ∧
    (3 : ℝ)/10 ≤ a+2*c ∧ (3 : ℝ)/10 ≤ b+2*c ∧
    (2 : ℝ)/5 ≤ a+b+2*c ∧
    (3 : ℝ)/10 ≤ a+2*d ∧ (3 : ℝ)/10 ≤ b+2*d ∧
    (2 : ℝ)/5 ≤ a+b+2*d ∧ min a b ≤ c

theorem pattern_clipped_sparse
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FourAggregatePattern G) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (h : PatternClippedRegion G P w) :
    OrdinaryHalf G w := by
  rcases h with ⟨⟨hI, hp⟩, hc, hd, hac, hbc, habc, had, hbd, habd, hmin⟩
  apply pattern_sparse_mask G P w hw hI hp
  exact two_component_cost_le_clipped_pair_min
    (setMass w P.A) (setMass w P.B) (setMass w P.C) (setMass w P.D)
    (setMass_nonneg w hw P.A) (setMass_nonneg w hw P.B)
    hc hd hac hbc habc had hbd habd hmin

/-- Coordinates for the AM--GM disk: the second coordinate equals the
pivot-neighbor mass plus the residual mass placed on the pivot. -/
noncomputable def patternU (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) : ℝ := setMass w P.A+setMass w P.B

noncomputable def patternV (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) : ℝ := (1 : ℝ)/2-
      (setMass w P.A+setMass w P.B+setMass w P.D)

theorem patternU_nonneg (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) : 0 ≤ patternU G P w :=
  add_nonneg (setMass_nonneg w hw P.A) (setMass_nonneg w hw P.B)

theorem patternV_eq_neighbor_add_residual
    (G : SimpleGraph V) (P : FourAggregatePattern G) (w : V → ℝ) :
    patternV G P w =
      setMass w P.C+((1 : ℝ)/2-setMass w P.mask) := by
  rw [pattern_mass_partition G P w]
  unfold patternV
  ring

theorem patternV_nonneg (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hI : setMass w P.mask ≤ (1 : ℝ)/2) : 0 ≤ patternV G P w := by
  rw [patternV_eq_neighbor_add_residual]
  exact add_nonneg (setMass_nonneg w hw P.C) (sub_nonneg.mpr hI)

/-- Any valid disk certificate in the two aggregate coordinates supplies a
sparse ordinary half through the same graph upper bound. -/
theorem pattern_pair_norm_sparse
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FourAggregatePattern G) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hf : PatternFeasible G P w)
    (hnorm : (patternU G P w)^2+(patternV G P w)^2 ≤ (2 : ℝ)/25) :
    OrdinaryHalf G w := by
  apply pattern_sparse_mask G P w hw hf.1 hf.2
  apply two_component_cost_le_of_pair_norm
  have hsecond :
      setMass w P.C+((1 : ℝ)/2-
        (setMass w P.A+setMass w P.B+setMass w P.C+setMass w P.D)) =
      patternV G P w := by unfold patternV; ring
  rw [hsecond]
  exact hnorm

end VegaSparseHalfCertificate

namespace MathFleetVegaStructure

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance


theorem adj_symmetric : ∀ x y : V, adj x y ↔ adj y x := by decide
theorem adj_triangle_free :
    ∀ x y z : V, adj x y → adj y z → ¬ adj x z := by decide
end MathFleetVegaStructure
namespace MathFleetCanonicalVega

open scoped Classical

def graph : SimpleGraph MathFleetVegaStructure.V where
  Adj := MathFleetVegaStructure.adj
  symm := ⟨fun x y h => (MathFleetVegaStructure.adj_symmetric x y).mp h⟩
  loopless := ⟨fun x h => MathFleetVegaStructure.adj_triangle_free x x x h h h⟩

instance : DecidableRel graph.Adj := by
  change DecidableRel MathFleetVegaStructure.adj
  infer_instance

end MathFleetCanonicalVega


namespace MathFleetFourAggregateVega
open VegaSparseHalfCertificate
abbrev V := MathFleetVegaStructure.V
abbrev graph := MathFleetCanonicalVega.graph
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Compact finite data in the same order as the external exact catalog. -/
structure PatternCode where
  mask : ℕ
  pivot : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  deriving DecidableEq

def vertexIndex : V → ℕ
  | Sum.inl i => i.val
  | Sum.inr i => 8+i.val

def decodeVertex (j : ℕ) : V :=
  if j < 8 then Sum.inl ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  else Sum.inr ⟨j % 8, Nat.mod_lt _ (by decide)⟩

def decodeMask (m : ℕ) : Finset V :=
  Finset.univ.filter (fun v => (m / 2^(vertexIndex v)) % 2 = 1)

/-- All graph conditions used by the generic energy upper bound.
No complete bipartite requirement is imposed on the two shore classes. -/
def IsValid (t : PatternCode) : Prop :=
  let I := decodeMask t.mask
  let A := decodeMask t.A
  let B := decodeMask t.B
  let C := decodeMask t.C
  let D := decodeMask t.D
  let j := decodeVertex t.pivot
  t.pivot < 16 ∧ I = A ∪ B ∪ C ∪ D ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
    Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧ j ∉ I ∧
    (∀ u ∈ I, ∀ v ∈ I, graph.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
    (∀ u ∈ I, graph.Adj j u → u ∈ C)

instance (t : PatternCode) : Decidable (IsValid t) := by
  unfold IsValid
  infer_instance

def decodePattern (t : PatternCode) (h : IsValid t) :
    FourAggregatePattern graph := by
  rcases h with ⟨_, hp, hAB, hAC, hAD, hBC, hBD, hCD, hj, hi, hn⟩
  exact {
    mask := decodeMask t.mask
    A := decodeMask t.A
    B := decodeMask t.B
    C := decodeMask t.C
    D := decodeMask t.D
    pivot := decodeVertex t.pivot
    partition := hp
    disAB := hAB
    disAC := hAC
    disAD := hAD
    disBC := hBC
    disBD := hBD
    disCD := hCD
    pivot_not_mem := hj
    inside := hi
    pivot_neighbors := hn
  }

/-- Each forty-record block is checked by ordinary kernel reduction. -/

def rawBlock00 : Fin 40 → PatternCode := ![
  ⟨344, 14, 8, 64, 256, 16⟩, ⟨360, 14, 8, 64, 256, 32⟩, ⟨376, 14, 8, 64, 256, 48⟩, ⟨424, 14, 8, 128, 256, 32⟩,
  ⟨432, 14, 16, 128, 256, 32⟩, ⟨440, 14, 24, 128, 256, 32⟩, ⟨464, 14, 16, 128, 256, 64⟩, ⟨488, 14, 8, 192, 256, 32⟩,
  ⟨496, 14, 16, 128, 256, 96⟩, ⟨504, 14, 24, 192, 256, 32⟩, ⟨579, 15, 2, 64, 512, 1⟩, ⟨581, 15, 4, 64, 512, 1⟩,
  ⟨583, 15, 6, 64, 512, 1⟩, ⟨645, 15, 4, 128, 512, 1⟩, ⟨646, 15, 4, 128, 512, 2⟩, ⟨647, 15, 4, 128, 512, 3⟩,
  ⟨706, 15, 2, 64, 512, 128⟩, ⟨707, 15, 2, 64, 512, 129⟩, ⟨709, 15, 4, 192, 512, 1⟩, ⟨711, 15, 6, 192, 512, 1⟩,
  ⟨1035, 14, 1, 8, 1024, 2⟩, ⟨1037, 14, 1, 8, 1024, 4⟩, ⟨1039, 14, 1, 8, 1024, 6⟩, ⟨1045, 14, 1, 16, 1024, 4⟩,
  ⟨1046, 14, 2, 16, 1024, 4⟩, ⟨1047, 14, 3, 16, 1024, 4⟩, ⟨1050, 14, 2, 16, 1024, 8⟩, ⟨1053, 14, 1, 24, 1024, 4⟩,
  ⟨1054, 14, 2, 16, 1024, 12⟩, ⟨1055, 14, 3, 24, 1024, 4⟩, ⟨1066, 14, 2, 32, 1024, 8⟩, ⟨1068, 14, 4, 32, 1024, 8⟩,
  ⟨1070, 14, 6, 32, 1024, 8⟩, ⟨1076, 14, 4, 32, 1024, 16⟩, ⟨1082, 14, 2, 48, 1024, 8⟩, ⟨1084, 14, 4, 32, 1024, 24⟩,
  ⟨1086, 14, 6, 48, 1024, 8⟩, ⟨1290, 12, 2, 256, 8, 1024⟩, ⟨1292, 12, 4, 256, 8, 1024⟩, ⟨1294, 12, 6, 256, 8, 1024⟩
]

theorem rawBlock00_valid : ∀ k : Fin 40, IsValid (rawBlock00 k) := by decide

def rawBlock01 : Fin 40 → PatternCode := ![
  ⟨1300, 12, 4, 256, 16, 1024⟩, ⟨1308, 12, 4, 256, 24, 1024⟩, ⟨1360, 12, 64, 1024, 16, 256⟩, ⟨1376, 12, 64, 1024, 32, 256⟩,
  ⟨1392, 12, 64, 1024, 48, 256⟩, ⟨1440, 12, 128, 1024, 32, 256⟩, ⟨1504, 12, 192, 1024, 32, 256⟩, ⟨2136, 15, 8, 64, 2048, 16⟩,
  ⟨2152, 15, 8, 64, 2048, 32⟩, ⟨2168, 15, 8, 64, 2048, 48⟩, ⟨2216, 15, 8, 128, 2048, 32⟩, ⟨2224, 15, 16, 128, 2048, 32⟩,
  ⟨2232, 15, 24, 128, 2048, 32⟩, ⟨2256, 15, 16, 128, 2048, 64⟩, ⟨2280, 15, 8, 192, 2048, 32⟩, ⟨2288, 15, 16, 128, 2048, 96⟩,
  ⟨2296, 15, 24, 192, 2048, 32⟩, ⟨2376, 14, 8, 64, 256, 2048⟩, ⟨2376, 15, 8, 64, 2048, 256⟩, ⟨2392, 14, 8, 64, 256, 2064⟩,
  ⟨2392, 15, 8, 64, 2048, 272⟩, ⟨2408, 14, 8, 64, 256, 2080⟩, ⟨2408, 15, 8, 64, 2048, 288⟩, ⟨2424, 14, 8, 64, 256, 2096⟩,
  ⟨2424, 15, 8, 64, 2048, 304⟩, ⟨2440, 14, 8, 128, 256, 2048⟩, ⟨2440, 15, 8, 128, 2048, 256⟩, ⟨2448, 14, 16, 128, 256, 2048⟩,
  ⟨2448, 15, 16, 128, 2048, 256⟩, ⟨2456, 14, 24, 128, 256, 2048⟩, ⟨2456, 15, 24, 128, 2048, 256⟩, ⟨2472, 14, 8, 128, 256, 2080⟩,
  ⟨2472, 15, 8, 128, 2048, 288⟩, ⟨2480, 14, 16, 128, 256, 2080⟩, ⟨2480, 15, 16, 128, 2048, 288⟩, ⟨2488, 14, 24, 128, 256, 2080⟩,
  ⟨2488, 15, 24, 128, 2048, 288⟩, ⟨2504, 14, 8, 192, 256, 2048⟩, ⟨2504, 15, 8, 192, 2048, 256⟩, ⟨2512, 14, 16, 128, 256, 2112⟩
]

theorem rawBlock01_valid : ∀ k : Fin 40, IsValid (rawBlock01 k) := by decide

def rawBlock02 : Fin 40 → PatternCode := ![
  ⟨2512, 15, 16, 128, 2048, 320⟩, ⟨2520, 14, 24, 192, 256, 2048⟩, ⟨2520, 15, 24, 192, 2048, 256⟩, ⟨2536, 14, 8, 192, 256, 2080⟩,
  ⟨2536, 15, 8, 192, 2048, 288⟩, ⟨2544, 14, 16, 128, 256, 2144⟩, ⟨2544, 15, 16, 128, 2048, 352⟩, ⟨2552, 14, 24, 192, 256, 2080⟩,
  ⟨2552, 15, 24, 192, 2048, 288⟩, ⟨2625, 13, 1, 2048, 64, 512⟩, ⟨2640, 13, 16, 512, 64, 2048⟩, ⟨2656, 13, 32, 512, 64, 2048⟩,
  ⟨2672, 13, 48, 512, 64, 2048⟩, ⟨2689, 13, 1, 2048, 128, 512⟩, ⟨2690, 13, 2, 2048, 128, 512⟩, ⟨2691, 13, 3, 2048, 128, 512⟩,
  ⟨2720, 13, 32, 512, 128, 2048⟩, ⟨2753, 13, 1, 2048, 192, 512⟩, ⟨2784, 13, 32, 512, 192, 2048⟩, ⟨2880, 12, 256, 512, 2048, 64⟩,
  ⟨2944, 12, 256, 512, 2048, 128⟩, ⟨3008, 12, 256, 512, 2048, 192⟩, ⟨3336, 13, 1024, 2048, 256, 8⟩, ⟨3344, 13, 1024, 2048, 256, 16⟩,
  ⟨3352, 13, 1024, 2048, 256, 24⟩, ⟨3360, 13, 1024, 2048, 256, 32⟩, ⟨3368, 13, 1024, 2048, 256, 40⟩, ⟨3376, 13, 1024, 2048, 256, 48⟩,
  ⟨3384, 13, 1024, 2048, 256, 56⟩, ⟨4163, 14, 2, 64, 4096, 1⟩, ⟨4165, 14, 4, 64, 4096, 1⟩, ⟨4167, 14, 6, 64, 4096, 1⟩,
  ⟨4229, 14, 4, 128, 4096, 1⟩, ⟨4230, 14, 4, 128, 4096, 2⟩, ⟨4231, 14, 4, 128, 4096, 3⟩, ⟨4290, 14, 2, 64, 4096, 128⟩,
  ⟨4291, 14, 2, 64, 4096, 129⟩, ⟨4293, 14, 4, 192, 4096, 1⟩, ⟨4295, 14, 6, 192, 4096, 1⟩, ⟨4417, 10, 1, 256, 64, 4096⟩
]

theorem rawBlock02_valid : ∀ k : Fin 40, IsValid (rawBlock02 k) := by decide

def rawBlock03 : Fin 40 → PatternCode := ![
  ⟨4432, 10, 16, 4096, 64, 256⟩, ⟨4448, 10, 32, 4096, 64, 256⟩, ⟨4464, 10, 48, 4096, 64, 256⟩, ⟨4481, 10, 1, 256, 128, 4096⟩,
  ⟨4482, 10, 2, 256, 128, 4096⟩, ⟨4483, 10, 3, 256, 128, 4096⟩, ⟨4512, 10, 32, 4096, 128, 256⟩, ⟨4545, 10, 1, 256, 192, 4096⟩,
  ⟨4576, 10, 32, 4096, 192, 256⟩, ⟨4674, 14, 2, 64, 4096, 512⟩, ⟨4674, 15, 2, 64, 512, 4096⟩, ⟨4675, 14, 2, 64, 4096, 513⟩,
  ⟨4675, 15, 2, 64, 512, 4097⟩, ⟨4676, 14, 4, 64, 4096, 512⟩, ⟨4676, 15, 4, 64, 512, 4096⟩, ⟨4677, 14, 4, 64, 4096, 513⟩,
  ⟨4677, 15, 4, 64, 512, 4097⟩, ⟨4678, 14, 6, 64, 4096, 512⟩, ⟨4678, 15, 6, 64, 512, 4096⟩, ⟨4679, 14, 6, 64, 4096, 513⟩,
  ⟨4679, 15, 6, 64, 512, 4097⟩, ⟨4740, 14, 4, 128, 4096, 512⟩, ⟨4740, 15, 4, 128, 512, 4096⟩, ⟨4741, 14, 4, 128, 4096, 513⟩,
  ⟨4741, 15, 4, 128, 512, 4097⟩, ⟨4742, 14, 4, 128, 4096, 514⟩, ⟨4742, 15, 4, 128, 512, 4098⟩, ⟨4743, 14, 4, 128, 4096, 515⟩,
  ⟨4743, 15, 4, 128, 512, 4099⟩, ⟨4802, 14, 2, 64, 4096, 640⟩, ⟨4802, 15, 2, 64, 512, 4224⟩, ⟨4803, 14, 2, 64, 4096, 641⟩,
  ⟨4803, 15, 2, 64, 512, 4225⟩, ⟨4804, 14, 4, 192, 4096, 512⟩, ⟨4804, 15, 4, 192, 512, 4096⟩, ⟨4805, 14, 4, 192, 4096, 513⟩,
  ⟨4805, 15, 4, 192, 512, 4097⟩, ⟨4806, 14, 6, 192, 4096, 512⟩, ⟨4806, 15, 6, 192, 512, 4096⟩, ⟨4807, 14, 6, 192, 4096, 513⟩
]

theorem rawBlock03_valid : ∀ k : Fin 40, IsValid (rawBlock03 k) := by decide

def rawBlock04 : Fin 40 → PatternCode := ![
  ⟨4807, 15, 6, 192, 512, 4097⟩, ⟨4928, 11, 256, 512, 4096, 64⟩, ⟨4992, 11, 256, 512, 4096, 128⟩, ⟨5056, 11, 256, 512, 4096, 192⟩,
  ⟨5130, 8, 8, 4096, 2, 1024⟩, ⟨5132, 8, 8, 4096, 4, 1024⟩, ⟨5134, 8, 8, 4096, 6, 1024⟩, ⟨5140, 8, 16, 4096, 4, 1024⟩,
  ⟨5148, 8, 24, 4096, 4, 1024⟩, ⟨5185, 8, 64, 1024, 1, 4096⟩, ⟨5249, 8, 128, 1024, 1, 4096⟩, ⟨5250, 8, 128, 1024, 2, 4096⟩,
  ⟨5251, 8, 128, 1024, 3, 4096⟩, ⟨5313, 8, 192, 1024, 1, 4096⟩, ⟨5377, 6, 1, 256, 1024, 4096⟩, ⟨5377, 7, 1, 256, 1024, 4096⟩,
  ⟨5378, 3, 2, 256, 4096, 1024⟩, ⟨5378, 7, 2, 256, 1024, 4096⟩, ⟨5379, 7, 3, 256, 1024, 4096⟩, ⟨5380, 3, 4, 256, 4096, 1024⟩,
  ⟨5380, 4, 4, 256, 4096, 1024⟩, ⟨5382, 3, 6, 256, 4096, 1024⟩, ⟨5384, 1, 8, 4096, 256, 1024⟩, ⟨5384, 2, 8, 4096, 256, 1024⟩,
  ⟨5392, 2, 16, 4096, 256, 1024⟩, ⟨5392, 6, 16, 4096, 1024, 256⟩, ⟨5400, 2, 24, 4096, 256, 1024⟩, ⟨5408, 6, 32, 4096, 1024, 256⟩,
  ⟨5408, 7, 32, 4096, 1024, 256⟩, ⟨5424, 6, 48, 4096, 1024, 256⟩, ⟨5440, 0, 64, 1024, 256, 4096⟩, ⟨5440, 4, 64, 1024, 4096, 256⟩,
  ⟨5440, 5, 64, 1024, 4096, 256⟩, ⟨5504, 0, 128, 1024, 256, 4096⟩, ⟨5504, 1, 128, 1024, 256, 4096⟩, ⟨5504, 5, 128, 1024, 4096, 256⟩,
  ⟨5568, 0, 192, 1024, 256, 4096⟩, ⟨5568, 5, 192, 1024, 4096, 256⟩, ⟨5633, 13, 512, 1024, 4096, 1⟩, ⟨5634, 13, 512, 1024, 4096, 2⟩
]

theorem rawBlock04_valid : ∀ k : Fin 40, IsValid (rawBlock04 k) := by decide

def rawBlock05 : Fin 40 → PatternCode := ![
  ⟨5635, 13, 512, 1024, 4096, 3⟩, ⟨5636, 13, 512, 1024, 4096, 4⟩, ⟨5637, 13, 512, 1024, 4096, 5⟩, ⟨5638, 13, 512, 1024, 4096, 6⟩,
  ⟨5639, 13, 512, 1024, 4096, 7⟩, ⟨6464, 9, 2048, 4096, 256, 64⟩, ⟨6528, 9, 2048, 4096, 256, 128⟩, ⟨6592, 9, 2048, 4096, 256, 192⟩,
  ⟨6720, 8, 2048, 4096, 512, 64⟩, ⟨6784, 8, 2048, 4096, 512, 128⟩, ⟨6848, 8, 2048, 4096, 512, 192⟩, ⟨8203, 15, 1, 8, 8192, 2⟩,
  ⟨8205, 15, 1, 8, 8192, 4⟩, ⟨8207, 15, 1, 8, 8192, 6⟩, ⟨8213, 15, 1, 16, 8192, 4⟩, ⟨8214, 15, 2, 16, 8192, 4⟩,
  ⟨8215, 15, 3, 16, 8192, 4⟩, ⟨8218, 15, 2, 16, 8192, 8⟩, ⟨8221, 15, 1, 24, 8192, 4⟩, ⟨8222, 15, 2, 16, 8192, 12⟩,
  ⟨8223, 15, 3, 24, 8192, 4⟩, ⟨8234, 15, 2, 32, 8192, 8⟩, ⟨8236, 15, 4, 32, 8192, 8⟩, ⟨8238, 15, 6, 32, 8192, 8⟩,
  ⟨8244, 15, 4, 32, 8192, 16⟩, ⟨8250, 15, 2, 48, 8192, 8⟩, ⟨8252, 15, 4, 32, 8192, 24⟩, ⟨8254, 15, 6, 48, 8192, 8⟩,
  ⟨8714, 11, 8, 512, 2, 8192⟩, ⟨8716, 11, 8, 512, 4, 8192⟩, ⟨8718, 11, 8, 512, 6, 8192⟩, ⟨8724, 11, 16, 512, 4, 8192⟩,
  ⟨8732, 11, 24, 512, 4, 8192⟩, ⟨8769, 11, 64, 8192, 1, 512⟩, ⟨8833, 11, 128, 8192, 1, 512⟩, ⟨8834, 11, 128, 8192, 2, 512⟩,
  ⟨8835, 11, 128, 8192, 3, 512⟩, ⟨8897, 11, 192, 8192, 1, 512⟩, ⟨9225, 14, 1, 8, 1024, 8192⟩, ⟨9225, 15, 1, 8, 8192, 1024⟩
]

theorem rawBlock05_valid : ∀ k : Fin 40, IsValid (rawBlock05 k) := by decide

def rawBlock06 : Fin 40 → PatternCode := ![
  ⟨9227, 14, 1, 8, 1024, 8194⟩, ⟨9227, 15, 1, 8, 8192, 1026⟩, ⟨9229, 14, 1, 8, 1024, 8196⟩, ⟨9229, 15, 1, 8, 8192, 1028⟩,
  ⟨9231, 14, 1, 8, 1024, 8198⟩, ⟨9231, 15, 1, 8, 8192, 1030⟩, ⟨9233, 14, 1, 16, 1024, 8192⟩, ⟨9233, 15, 1, 16, 8192, 1024⟩,
  ⟨9234, 14, 2, 16, 1024, 8192⟩, ⟨9234, 15, 2, 16, 8192, 1024⟩, ⟨9235, 14, 3, 16, 1024, 8192⟩, ⟨9235, 15, 3, 16, 8192, 1024⟩,
  ⟨9237, 14, 1, 16, 1024, 8196⟩, ⟨9237, 15, 1, 16, 8192, 1028⟩, ⟨9238, 14, 2, 16, 1024, 8196⟩, ⟨9238, 15, 2, 16, 8192, 1028⟩,
  ⟨9239, 14, 3, 16, 1024, 8196⟩, ⟨9239, 15, 3, 16, 8192, 1028⟩, ⟨9241, 14, 1, 24, 1024, 8192⟩, ⟨9241, 15, 1, 24, 8192, 1024⟩,
  ⟨9242, 14, 2, 16, 1024, 8200⟩, ⟨9242, 15, 2, 16, 8192, 1032⟩, ⟨9243, 14, 3, 24, 1024, 8192⟩, ⟨9243, 15, 3, 24, 8192, 1024⟩,
  ⟨9245, 14, 1, 24, 1024, 8196⟩, ⟨9245, 15, 1, 24, 8192, 1028⟩, ⟨9246, 14, 2, 16, 1024, 8204⟩, ⟨9246, 15, 2, 16, 8192, 1036⟩,
  ⟨9247, 14, 3, 24, 1024, 8196⟩, ⟨9247, 15, 3, 24, 8192, 1028⟩, ⟨9249, 14, 1, 32, 1024, 8192⟩, ⟨9249, 15, 1, 32, 8192, 1024⟩,
  ⟨9250, 14, 2, 32, 1024, 8192⟩, ⟨9250, 15, 2, 32, 8192, 1024⟩, ⟨9251, 14, 3, 32, 1024, 8192⟩, ⟨9251, 15, 3, 32, 8192, 1024⟩,
  ⟨9252, 14, 4, 32, 1024, 8192⟩, ⟨9252, 15, 4, 32, 8192, 1024⟩, ⟨9253, 14, 5, 32, 1024, 8192⟩, ⟨9253, 15, 5, 32, 8192, 1024⟩
]

theorem rawBlock06_valid : ∀ k : Fin 40, IsValid (rawBlock06 k) := by decide

def rawBlock07 : Fin 40 → PatternCode := ![
  ⟨9254, 14, 6, 32, 1024, 8192⟩, ⟨9254, 15, 6, 32, 8192, 1024⟩, ⟨9255, 14, 7, 32, 1024, 8192⟩, ⟨9255, 15, 7, 32, 8192, 1024⟩,
  ⟨9257, 14, 1, 40, 1024, 8192⟩, ⟨9257, 15, 1, 40, 8192, 1024⟩, ⟨9258, 14, 2, 32, 1024, 8200⟩, ⟨9258, 15, 2, 32, 8192, 1032⟩,
  ⟨9259, 14, 3, 40, 1024, 8192⟩, ⟨9259, 15, 3, 40, 8192, 1024⟩, ⟨9260, 14, 4, 32, 1024, 8200⟩, ⟨9260, 15, 4, 32, 8192, 1032⟩,
  ⟨9261, 14, 5, 40, 1024, 8192⟩, ⟨9261, 15, 5, 40, 8192, 1024⟩, ⟨9262, 14, 6, 32, 1024, 8200⟩, ⟨9262, 15, 6, 32, 8192, 1032⟩,
  ⟨9263, 14, 7, 40, 1024, 8192⟩, ⟨9263, 15, 7, 40, 8192, 1024⟩, ⟨9265, 14, 1, 48, 1024, 8192⟩, ⟨9265, 15, 1, 48, 8192, 1024⟩,
  ⟨9266, 14, 2, 48, 1024, 8192⟩, ⟨9266, 15, 2, 48, 8192, 1024⟩, ⟨9267, 14, 3, 48, 1024, 8192⟩, ⟨9267, 15, 3, 48, 8192, 1024⟩,
  ⟨9268, 14, 4, 32, 1024, 8208⟩, ⟨9268, 15, 4, 32, 8192, 1040⟩, ⟨9269, 14, 5, 48, 1024, 8192⟩, ⟨9269, 15, 5, 48, 8192, 1024⟩,
  ⟨9270, 14, 6, 48, 1024, 8192⟩, ⟨9270, 15, 6, 48, 8192, 1024⟩, ⟨9271, 14, 7, 48, 1024, 8192⟩, ⟨9271, 15, 7, 48, 8192, 1024⟩,
  ⟨9273, 14, 1, 56, 1024, 8192⟩, ⟨9273, 15, 1, 56, 8192, 1024⟩, ⟨9274, 14, 2, 48, 1024, 8200⟩, ⟨9274, 15, 2, 48, 8192, 1032⟩,
  ⟨9275, 14, 3, 56, 1024, 8192⟩, ⟨9275, 15, 3, 56, 8192, 1024⟩, ⟨9276, 14, 4, 32, 1024, 8216⟩, ⟨9276, 15, 4, 32, 8192, 1048⟩
]

theorem rawBlock07_valid : ∀ k : Fin 40, IsValid (rawBlock07 k) := by decide

def rawBlock08 : Fin 40 → PatternCode := ![
  ⟨9277, 14, 5, 56, 1024, 8192⟩, ⟨9277, 15, 5, 56, 8192, 1024⟩, ⟨9278, 14, 6, 48, 1024, 8200⟩, ⟨9278, 15, 6, 48, 8192, 1032⟩,
  ⟨9279, 14, 7, 56, 1024, 8192⟩, ⟨9279, 15, 7, 56, 8192, 1024⟩, ⟨9480, 11, 256, 8192, 1024, 8⟩, ⟨9488, 11, 256, 8192, 1024, 16⟩,
  ⟨9496, 11, 256, 8192, 1024, 24⟩, ⟨9504, 11, 256, 8192, 1024, 32⟩, ⟨9512, 11, 256, 8192, 1024, 40⟩, ⟨9520, 11, 256, 8192, 1024, 48⟩,
  ⟨9528, 11, 256, 8192, 1024, 56⟩, ⟨9729, 12, 512, 1024, 8192, 1⟩, ⟨9730, 12, 512, 1024, 8192, 2⟩, ⟨9731, 12, 512, 1024, 8192, 3⟩,
  ⟨9732, 12, 512, 1024, 8192, 4⟩, ⟨9733, 12, 512, 1024, 8192, 5⟩, ⟨9734, 12, 512, 1024, 8192, 6⟩, ⟨9735, 12, 512, 1024, 8192, 7⟩,
  ⟨10250, 9, 2, 2048, 8, 8192⟩, ⟨10252, 9, 4, 2048, 8, 8192⟩, ⟨10254, 9, 6, 2048, 8, 8192⟩, ⟨10260, 9, 4, 2048, 16, 8192⟩,
  ⟨10268, 9, 4, 2048, 24, 8192⟩, ⟨10320, 9, 64, 8192, 16, 2048⟩, ⟨10336, 9, 64, 8192, 32, 2048⟩, ⟨10352, 9, 64, 8192, 48, 2048⟩,
  ⟨10400, 9, 128, 8192, 32, 2048⟩, ⟨10464, 9, 192, 8192, 32, 2048⟩, ⟨10504, 10, 256, 8192, 2048, 8⟩, ⟨10512, 10, 256, 8192, 2048, 16⟩,
  ⟨10520, 10, 256, 8192, 2048, 24⟩, ⟨10528, 10, 256, 8192, 2048, 32⟩, ⟨10536, 10, 256, 8192, 2048, 40⟩, ⟨10544, 10, 256, 8192, 2048, 48⟩,
  ⟨10552, 10, 256, 8192, 2048, 56⟩, ⟨10753, 6, 1, 2048, 8192, 512⟩, ⟨10753, 7, 1, 2048, 8192, 512⟩, ⟨10754, 3, 2, 2048, 512, 8192⟩
]

theorem rawBlock08_valid : ∀ k : Fin 40, IsValid (rawBlock08 k) := by decide

def rawBlock09 : Fin 40 → PatternCode := ![
  ⟨10754, 7, 2, 2048, 8192, 512⟩, ⟨10755, 7, 3, 2048, 8192, 512⟩, ⟨10756, 3, 4, 2048, 512, 8192⟩, ⟨10756, 4, 4, 2048, 512, 8192⟩,
  ⟨10758, 3, 6, 2048, 512, 8192⟩, ⟨10760, 1, 8, 512, 2048, 8192⟩, ⟨10760, 2, 8, 512, 2048, 8192⟩, ⟨10768, 2, 16, 512, 2048, 8192⟩,
  ⟨10768, 6, 16, 512, 8192, 2048⟩, ⟨10776, 2, 24, 512, 2048, 8192⟩, ⟨10784, 6, 32, 512, 8192, 2048⟩, ⟨10784, 7, 32, 512, 8192, 2048⟩,
  ⟨10800, 6, 48, 512, 8192, 2048⟩, ⟨10816, 0, 64, 8192, 2048, 512⟩, ⟨10816, 4, 64, 8192, 512, 2048⟩, ⟨10816, 5, 64, 8192, 512, 2048⟩,
  ⟨10880, 0, 128, 8192, 2048, 512⟩, ⟨10880, 1, 128, 8192, 2048, 512⟩, ⟨10880, 5, 128, 8192, 512, 2048⟩, ⟨10944, 0, 192, 8192, 2048, 512⟩,
  ⟨10944, 5, 192, 8192, 512, 2048⟩, ⟨11272, 8, 1024, 2048, 8192, 8⟩, ⟨11280, 8, 1024, 2048, 8192, 16⟩, ⟨11288, 8, 1024, 2048, 8192, 24⟩,
  ⟨11296, 8, 1024, 2048, 8192, 32⟩, ⟨11304, 8, 1024, 2048, 8192, 40⟩, ⟨11312, 8, 1024, 2048, 8192, 48⟩, ⟨11320, 8, 1024, 2048, 8192, 56⟩,
  ⟨12801, 10, 4096, 8192, 512, 1⟩, ⟨12802, 10, 4096, 8192, 512, 2⟩, ⟨12803, 10, 4096, 8192, 512, 3⟩, ⟨12804, 10, 4096, 8192, 512, 4⟩,
  ⟨12805, 10, 4096, 8192, 512, 5⟩, ⟨12806, 10, 4096, 8192, 512, 6⟩, ⟨12807, 10, 4096, 8192, 512, 7⟩, ⟨13313, 9, 4096, 8192, 1024, 1⟩,
  ⟨13314, 9, 4096, 8192, 1024, 2⟩, ⟨13315, 9, 4096, 8192, 1024, 3⟩, ⟨13316, 9, 4096, 8192, 1024, 4⟩, ⟨13317, 9, 4096, 8192, 1024, 5⟩
]

theorem rawBlock09_valid : ∀ k : Fin 40, IsValid (rawBlock09 k) := by decide

def rawBlock10 : Fin 40 → PatternCode := ![
  ⟨13318, 9, 4096, 8192, 1024, 6⟩, ⟨13319, 9, 4096, 8192, 1024, 7⟩, ⟨16395, 10, 1, 8, 16384, 2⟩, ⟨16395, 15, 1, 8, 16384, 2⟩,
  ⟨16397, 10, 1, 8, 16384, 4⟩, ⟨16397, 15, 1, 8, 16384, 4⟩, ⟨16399, 10, 1, 8, 16384, 6⟩, ⟨16399, 15, 1, 8, 16384, 6⟩,
  ⟨16405, 6, 1, 16, 4, 16384⟩, ⟨16405, 10, 1, 16, 16384, 4⟩, ⟨16405, 15, 1, 16, 16384, 4⟩, ⟨16406, 10, 2, 16, 16384, 4⟩,
  ⟨16406, 15, 2, 16, 16384, 4⟩, ⟨16407, 10, 3, 16, 16384, 4⟩, ⟨16407, 15, 3, 16, 16384, 4⟩, ⟨16410, 10, 2, 16, 16384, 8⟩,
  ⟨16410, 15, 2, 16, 16384, 8⟩, ⟨16413, 10, 1, 24, 16384, 4⟩, ⟨16413, 15, 1, 24, 16384, 4⟩, ⟨16414, 10, 2, 16, 16384, 12⟩,
  ⟨16414, 15, 2, 16, 16384, 12⟩, ⟨16415, 10, 3, 24, 16384, 4⟩, ⟨16415, 15, 3, 24, 16384, 4⟩, ⟨16426, 7, 2, 32, 8, 16384⟩,
  ⟨16426, 10, 2, 32, 16384, 8⟩, ⟨16426, 15, 2, 32, 16384, 8⟩, ⟨16428, 10, 4, 32, 16384, 8⟩, ⟨16428, 15, 4, 32, 16384, 8⟩,
  ⟨16430, 10, 6, 32, 16384, 8⟩, ⟨16430, 15, 6, 32, 16384, 8⟩, ⟨16436, 10, 4, 32, 16384, 16⟩, ⟨16436, 15, 4, 32, 16384, 16⟩,
  ⟨16442, 10, 2, 48, 16384, 8⟩, ⟨16442, 15, 2, 48, 16384, 8⟩, ⟨16444, 10, 4, 32, 16384, 24⟩, ⟨16444, 15, 4, 32, 16384, 24⟩,
  ⟨16446, 10, 6, 48, 16384, 8⟩, ⟨16446, 15, 6, 48, 16384, 8⟩, ⟨16451, 12, 2, 64, 16384, 1⟩, ⟨16451, 15, 2, 64, 16384, 1⟩
]

theorem rawBlock10_valid : ∀ k : Fin 40, IsValid (rawBlock10 k) := by decide

def rawBlock11 : Fin 40 → PatternCode := ![
  ⟨16453, 4, 4, 64, 1, 16384⟩, ⟨16453, 12, 4, 64, 16384, 1⟩, ⟨16453, 15, 4, 64, 16384, 1⟩, ⟨16455, 12, 6, 64, 16384, 1⟩,
  ⟨16455, 15, 6, 64, 16384, 1⟩, ⟨16465, 2, 1, 16, 64, 16384⟩, ⟨16465, 13, 1, 16, 64, 16384⟩, ⟨16465, 15, 1, 16, 16384, 64⟩,
  ⟨16468, 0, 4, 64, 16, 16384⟩, ⟨16468, 9, 4, 64, 16, 16384⟩, ⟨16468, 15, 4, 64, 16384, 16⟩, ⟨16472, 8, 8, 64, 16384, 16⟩,
  ⟨16472, 15, 8, 64, 16384, 16⟩, ⟨16476, 15, 12, 64, 16384, 16⟩, ⟨16481, 13, 1, 32, 64, 16384⟩, ⟨16481, 15, 1, 32, 16384, 64⟩,
  ⟨16488, 8, 8, 64, 16384, 32⟩, ⟨16488, 15, 8, 64, 16384, 32⟩, ⟨16497, 13, 1, 48, 64, 16384⟩, ⟨16497, 15, 1, 48, 16384, 64⟩,
  ⟨16500, 15, 4, 96, 16384, 16⟩, ⟨16504, 8, 8, 64, 16384, 48⟩, ⟨16504, 15, 8, 64, 16384, 48⟩, ⟨16508, 15, 12, 96, 16384, 16⟩,
  ⟨16517, 12, 4, 128, 16384, 1⟩, ⟨16517, 15, 4, 128, 16384, 1⟩, ⟨16518, 12, 4, 128, 16384, 2⟩, ⟨16518, 15, 4, 128, 16384, 2⟩,
  ⟨16519, 12, 4, 128, 16384, 3⟩, ⟨16519, 15, 4, 128, 16384, 3⟩, ⟨16522, 5, 8, 128, 2, 16384⟩, ⟨16522, 11, 8, 128, 2, 16384⟩,
  ⟨16522, 15, 8, 128, 16384, 2⟩, ⟨16523, 15, 8, 129, 16384, 2⟩, ⟨16526, 15, 12, 128, 16384, 2⟩, ⟨16527, 15, 12, 129, 16384, 2⟩,
  ⟨16545, 13, 1, 32, 128, 16384⟩, ⟨16545, 15, 1, 32, 16384, 128⟩, ⟨16546, 3, 2, 32, 128, 16384⟩, ⟨16546, 13, 2, 32, 128, 16384⟩
]

theorem rawBlock11_valid : ∀ k : Fin 40, IsValid (rawBlock11 k) := by decide

def rawBlock12 : Fin 40 → PatternCode := ![
  ⟨16546, 15, 2, 32, 16384, 128⟩, ⟨16547, 13, 3, 32, 128, 16384⟩, ⟨16547, 15, 3, 32, 16384, 128⟩, ⟨16552, 1, 8, 128, 32, 16384⟩,
  ⟨16552, 8, 8, 128, 16384, 32⟩, ⟨16552, 15, 8, 128, 16384, 32⟩, ⟨16560, 8, 16, 128, 16384, 32⟩, ⟨16560, 15, 16, 128, 16384, 32⟩,
  ⟨16568, 8, 24, 128, 16384, 32⟩, ⟨16568, 15, 24, 128, 16384, 32⟩, ⟨16578, 12, 2, 64, 16384, 128⟩, ⟨16578, 15, 2, 64, 16384, 128⟩,
  ⟨16579, 12, 2, 64, 16384, 129⟩, ⟨16579, 15, 2, 64, 16384, 129⟩, ⟨16581, 12, 4, 192, 16384, 1⟩, ⟨16581, 15, 4, 192, 16384, 1⟩,
  ⟨16583, 12, 6, 192, 16384, 1⟩, ⟨16583, 15, 6, 192, 16384, 1⟩, ⟨16592, 8, 16, 128, 16384, 64⟩, ⟨16592, 15, 16, 128, 16384, 64⟩,
  ⟨16593, 15, 16, 129, 16384, 64⟩, ⟨16609, 13, 1, 32, 192, 16384⟩, ⟨16609, 15, 1, 32, 16384, 192⟩, ⟨16610, 15, 2, 96, 16384, 128⟩,
  ⟨16611, 15, 3, 96, 16384, 128⟩, ⟨16616, 8, 8, 192, 16384, 32⟩, ⟨16616, 15, 8, 192, 16384, 32⟩, ⟨16624, 8, 16, 128, 16384, 96⟩,
  ⟨16624, 15, 16, 128, 16384, 96⟩, ⟨16625, 15, 48, 129, 16384, 64⟩, ⟨16632, 8, 24, 192, 16384, 32⟩, ⟨16632, 15, 24, 192, 16384, 32⟩,
  ⟨16664, 6, 256, 16384, 8, 16⟩, ⟨16680, 6, 256, 16384, 8, 32⟩, ⟨16680, 7, 256, 16384, 8, 32⟩, ⟨16688, 7, 256, 16384, 16, 32⟩,
  ⟨16696, 6, 256, 16384, 8, 48⟩, ⟨16696, 7, 256, 16384, 24, 32⟩, ⟨16720, 3, 256, 16384, 64, 16⟩, ⟨16720, 7, 256, 16384, 16, 64⟩
]

theorem rawBlock12_valid : ∀ k : Fin 40, IsValid (rawBlock12 k) := by decide

def rawBlock13 : Fin 40 → PatternCode := ![
  ⟨16736, 3, 256, 16384, 64, 32⟩, ⟨16752, 3, 256, 16384, 64, 48⟩, ⟨16752, 7, 256, 16384, 16, 96⟩, ⟨16800, 3, 256, 16384, 128, 32⟩,
  ⟨16800, 4, 256, 16384, 128, 32⟩, ⟨16832, 4, 256, 16384, 128, 64⟩, ⟨16864, 3, 256, 16384, 192, 32⟩, ⟨16864, 4, 256, 16384, 128, 96⟩,
  ⟨16906, 11, 8, 512, 2, 16384⟩, ⟨16908, 11, 8, 512, 4, 16384⟩, ⟨16910, 11, 8, 512, 6, 16384⟩, ⟨16916, 6, 16, 512, 4, 16384⟩,
  ⟨16916, 11, 16, 512, 4, 16384⟩, ⟨16917, 6, 16, 513, 4, 16384⟩, ⟨16924, 11, 24, 512, 4, 16384⟩, ⟨16962, 12, 2, 64, 16384, 512⟩,
  ⟨16963, 12, 2, 64, 16384, 513⟩, ⟨16963, 15, 2, 64, 16896, 1⟩, ⟨16964, 4, 4, 64, 512, 16384⟩, ⟨16964, 12, 4, 64, 16384, 512⟩,
  ⟨16965, 4, 4, 64, 513, 16384⟩, ⟨16965, 12, 4, 64, 16384, 513⟩, ⟨16965, 15, 4, 64, 16896, 1⟩, ⟨16966, 12, 6, 64, 16384, 512⟩,
  ⟨16967, 12, 6, 64, 16384, 513⟩, ⟨16967, 15, 6, 64, 16896, 1⟩, ⟨16976, 2, 16, 512, 64, 16384⟩, ⟨16976, 13, 16, 512, 64, 16384⟩,
  ⟨16977, 2, 16, 513, 64, 16384⟩, ⟨16977, 13, 16, 513, 64, 16384⟩, ⟨16992, 13, 32, 512, 64, 16384⟩, ⟨16993, 13, 32, 513, 64, 16384⟩,
  ⟨17008, 13, 48, 512, 64, 16384⟩, ⟨17009, 13, 48, 513, 64, 16384⟩, ⟨17028, 12, 4, 128, 16384, 512⟩, ⟨17029, 12, 4, 128, 16384, 513⟩,
  ⟨17029, 15, 4, 128, 16896, 1⟩, ⟨17030, 12, 4, 128, 16384, 514⟩, ⟨17030, 15, 4, 128, 16896, 2⟩, ⟨17031, 12, 4, 128, 16384, 515⟩
]

theorem rawBlock13_valid : ∀ k : Fin 40, IsValid (rawBlock13 k) := by decide

def rawBlock14 : Fin 40 → PatternCode := ![
  ⟨17031, 15, 4, 128, 16896, 3⟩, ⟨17034, 11, 8, 640, 2, 16384⟩, ⟨17056, 13, 32, 512, 128, 16384⟩, ⟨17057, 13, 32, 513, 128, 16384⟩,
  ⟨17058, 13, 32, 514, 128, 16384⟩, ⟨17059, 13, 32, 515, 128, 16384⟩, ⟨17090, 12, 2, 64, 16384, 640⟩, ⟨17090, 15, 2, 64, 16896, 128⟩,
  ⟨17091, 12, 2, 64, 16384, 641⟩, ⟨17091, 15, 2, 64, 16896, 129⟩, ⟨17092, 12, 4, 192, 16384, 512⟩, ⟨17093, 12, 4, 192, 16384, 513⟩,
  ⟨17093, 15, 4, 192, 16896, 1⟩, ⟨17094, 12, 6, 192, 16384, 512⟩, ⟨17095, 12, 6, 192, 16384, 513⟩, ⟨17095, 15, 6, 192, 16896, 1⟩,
  ⟨17120, 13, 32, 512, 192, 16384⟩, ⟨17121, 13, 32, 513, 192, 16384⟩, ⟨17411, 3, 1024, 16384, 1, 2⟩, ⟨17413, 3, 1024, 16384, 1, 4⟩,
  ⟨17413, 4, 1024, 16384, 1, 4⟩, ⟨17414, 4, 1024, 16384, 2, 4⟩, ⟨17415, 3, 1024, 16384, 1, 6⟩, ⟨17415, 4, 1024, 16384, 3, 4⟩,
  ⟨17418, 0, 1024, 16384, 8, 2⟩, ⟨17418, 4, 1024, 16384, 2, 8⟩, ⟨17418, 5, 1024, 16384, 2, 8⟩, ⟨17420, 0, 1024, 16384, 8, 4⟩,
  ⟨17420, 5, 1024, 16384, 4, 8⟩, ⟨17422, 0, 1024, 16384, 8, 6⟩, ⟨17422, 4, 1024, 16384, 2, 12⟩, ⟨17422, 5, 1024, 16384, 6, 8⟩,
  ⟨17428, 0, 1024, 16384, 16, 4⟩, ⟨17428, 1, 1024, 16384, 16, 4⟩, ⟨17428, 5, 1024, 16384, 4, 16⟩, ⟨17432, 1, 1024, 16384, 16, 8⟩,
  ⟨17436, 0, 1024, 16384, 24, 4⟩, ⟨17436, 1, 1024, 16384, 16, 12⟩, ⟨17436, 5, 1024, 16384, 4, 24⟩, ⟨17448, 1, 1024, 16384, 32, 8⟩
]

theorem rawBlock14_valid : ∀ k : Fin 40, IsValid (rawBlock14 k) := by decide

def rawBlock15 : Fin 40 → PatternCode := ![
  ⟨17448, 2, 1024, 16384, 32, 8⟩, ⟨17456, 2, 1024, 16384, 32, 16⟩, ⟨17464, 1, 1024, 16384, 48, 8⟩, ⟨17464, 2, 1024, 16384, 32, 24⟩,
  ⟨18442, 7, 2, 2048, 8, 16384⟩, ⟨18442, 9, 2, 2048, 8, 16384⟩, ⟨18444, 9, 4, 2048, 8, 16384⟩, ⟨18446, 9, 6, 2048, 8, 16384⟩,
  ⟨18452, 9, 4, 2048, 16, 16384⟩, ⟨18460, 9, 4, 2048, 24, 16384⟩, ⟨18474, 7, 2, 2080, 8, 16384⟩, ⟨18497, 13, 1, 2048, 64, 16384⟩,
  ⟨18504, 8, 8, 64, 16384, 2048⟩, ⟨18513, 13, 1, 2064, 64, 16384⟩, ⟨18516, 9, 4, 2112, 16, 16384⟩, ⟨18520, 8, 8, 64, 16384, 2064⟩,
  ⟨18520, 15, 8, 64, 18432, 16⟩, ⟨18529, 13, 1, 2080, 64, 16384⟩, ⟨18536, 8, 8, 64, 16384, 2080⟩, ⟨18536, 15, 8, 64, 18432, 32⟩,
  ⟨18545, 13, 1, 2096, 64, 16384⟩, ⟨18552, 8, 8, 64, 16384, 2096⟩, ⟨18552, 15, 8, 64, 18432, 48⟩, ⟨18561, 13, 1, 2048, 128, 16384⟩,
  ⟨18562, 3, 2, 2048, 128, 16384⟩, ⟨18562, 13, 2, 2048, 128, 16384⟩, ⟨18563, 13, 3, 2048, 128, 16384⟩, ⟨18568, 1, 8, 128, 2048, 16384⟩,
  ⟨18568, 8, 8, 128, 16384, 2048⟩, ⟨18576, 8, 16, 128, 16384, 2048⟩, ⟨18584, 8, 24, 128, 16384, 2048⟩, ⟨18593, 13, 1, 2080, 128, 16384⟩,
  ⟨18594, 3, 2, 2080, 128, 16384⟩, ⟨18594, 13, 2, 2080, 128, 16384⟩, ⟨18595, 13, 3, 2080, 128, 16384⟩, ⟨18600, 1, 8, 128, 2080, 16384⟩,
  ⟨18600, 8, 8, 128, 16384, 2080⟩, ⟨18600, 15, 8, 128, 18432, 32⟩, ⟨18608, 8, 16, 128, 16384, 2080⟩, ⟨18608, 15, 16, 128, 18432, 32⟩
]

theorem rawBlock15_valid : ∀ k : Fin 40, IsValid (rawBlock15 k) := by decide

def rawBlock16 : Fin 40 → PatternCode := ![
  ⟨18616, 8, 24, 128, 16384, 2080⟩, ⟨18616, 15, 24, 128, 18432, 32⟩, ⟨18625, 13, 1, 2048, 192, 16384⟩, ⟨18632, 8, 8, 192, 16384, 2048⟩,
  ⟨18640, 8, 16, 128, 16384, 2112⟩, ⟨18640, 15, 16, 128, 18432, 64⟩, ⟨18648, 8, 24, 192, 16384, 2048⟩, ⟨18657, 13, 1, 2080, 192, 16384⟩,
  ⟨18664, 8, 8, 192, 16384, 2080⟩, ⟨18664, 15, 8, 192, 18432, 32⟩, ⟨18672, 8, 16, 128, 16384, 2144⟩, ⟨18672, 15, 16, 128, 18432, 96⟩,
  ⟨18680, 8, 24, 192, 16384, 2080⟩, ⟨18680, 15, 24, 192, 18432, 32⟩, ⟨18696, 6, 256, 16384, 8, 2048⟩, ⟨18696, 7, 256, 16384, 8, 2048⟩,
  ⟨18704, 7, 256, 16384, 16, 2048⟩, ⟨18712, 6, 256, 16384, 8, 2064⟩, ⟨18712, 7, 256, 16384, 24, 2048⟩, ⟨18728, 6, 256, 16384, 8, 2080⟩,
  ⟨18728, 7, 256, 16384, 8, 2080⟩, ⟨18736, 7, 256, 16384, 16, 2080⟩, ⟨18744, 6, 256, 16384, 8, 2096⟩, ⟨18744, 7, 256, 16384, 24, 2080⟩,
  ⟨18752, 3, 256, 16384, 64, 2048⟩, ⟨18768, 3, 256, 16384, 64, 2064⟩, ⟨18768, 7, 256, 16384, 16, 2112⟩, ⟨18784, 3, 256, 16384, 64, 2080⟩,
  ⟨18800, 3, 256, 16384, 64, 2096⟩, ⟨18800, 7, 256, 16384, 16, 2144⟩, ⟨18816, 3, 256, 16384, 128, 2048⟩, ⟨18816, 4, 256, 16384, 128, 2048⟩,
  ⟨18848, 3, 256, 16384, 128, 2080⟩, ⟨18848, 4, 256, 16384, 128, 2080⟩, ⟨18880, 3, 256, 16384, 192, 2048⟩, ⟨18880, 4, 256, 16384, 128, 2112⟩,
  ⟨18912, 3, 256, 16384, 192, 2080⟩, ⟨18912, 4, 256, 16384, 128, 2144⟩, ⟨18946, 3, 2, 2048, 512, 16384⟩, ⟨18948, 3, 4, 2048, 512, 16384⟩
]

theorem rawBlock16_valid : ∀ k : Fin 40, IsValid (rawBlock16 k) := by decide

def rawBlock17 : Fin 40 → PatternCode := ![
  ⟨18948, 4, 4, 2048, 512, 16384⟩, ⟨18950, 3, 6, 2048, 512, 16384⟩, ⟨18952, 1, 8, 512, 2048, 16384⟩, ⟨18952, 2, 8, 512, 2048, 16384⟩,
  ⟨18960, 2, 16, 512, 2048, 16384⟩, ⟨18968, 2, 24, 512, 2048, 16384⟩, ⟨19009, 13, 1, 2048, 64, 16896⟩, ⟨19012, 4, 4, 2112, 512, 16384⟩,
  ⟨19024, 2, 16, 512, 2112, 16384⟩, ⟨19024, 13, 16, 512, 64, 18432⟩, ⟨19025, 13, 513, 2064, 64, 16384⟩, ⟨19040, 13, 32, 512, 64, 18432⟩,
  ⟨19041, 13, 513, 2080, 64, 16384⟩, ⟨19056, 13, 48, 512, 64, 18432⟩, ⟨19057, 13, 513, 2096, 64, 16384⟩, ⟨19073, 13, 1, 2048, 128, 16896⟩,
  ⟨19074, 3, 2, 2048, 640, 16384⟩, ⟨19074, 13, 2, 2048, 128, 16896⟩, ⟨19075, 13, 3, 2048, 128, 16896⟩, ⟨19080, 1, 8, 640, 2048, 16384⟩,
  ⟨19104, 13, 32, 512, 128, 18432⟩, ⟨19105, 13, 513, 2080, 128, 16384⟩, ⟨19106, 13, 514, 2080, 128, 16384⟩, ⟨19107, 13, 515, 2080, 128, 16384⟩,
  ⟨19137, 13, 1, 2048, 192, 16896⟩, ⟨19168, 13, 32, 512, 192, 18432⟩, ⟨19169, 13, 513, 2080, 192, 16384⟩, ⟨20483, 6, 4096, 16384, 2, 1⟩,
  ⟨20485, 6, 4096, 16384, 4, 1⟩, ⟨20485, 7, 4096, 16384, 4, 1⟩, ⟨20486, 7, 4096, 16384, 4, 2⟩, ⟨20487, 6, 4096, 16384, 6, 1⟩,
  ⟨20487, 7, 4096, 16384, 4, 3⟩, ⟨20545, 1, 4096, 16384, 64, 1⟩, ⟨20545, 2, 4096, 16384, 64, 1⟩, ⟨20609, 2, 4096, 16384, 128, 1⟩,
  ⟨20610, 2, 4096, 16384, 128, 2⟩, ⟨20610, 6, 4096, 16384, 2, 128⟩, ⟨20611, 2, 4096, 16384, 128, 3⟩, ⟨20611, 6, 4096, 16384, 2, 129⟩
]

theorem rawBlock17_valid : ∀ k : Fin 40, IsValid (rawBlock17 k) := by decide

def rawBlock18 : Fin 40 → PatternCode := ![
  ⟨20672, 1, 4096, 16384, 64, 128⟩, ⟨20673, 1, 4096, 16384, 64, 129⟩, ⟨20673, 2, 4096, 16384, 192, 1⟩, ⟨20994, 6, 4096, 16384, 2, 512⟩,
  ⟨20995, 6, 4096, 16384, 2, 513⟩, ⟨20996, 6, 4096, 16384, 4, 512⟩, ⟨20996, 7, 4096, 16384, 4, 512⟩, ⟨20997, 6, 4096, 16384, 4, 513⟩,
  ⟨20997, 7, 4096, 16384, 4, 513⟩, ⟨20998, 6, 4096, 16384, 6, 512⟩, ⟨20998, 7, 4096, 16384, 4, 514⟩, ⟨20999, 6, 4096, 16384, 6, 513⟩,
  ⟨20999, 7, 4096, 16384, 4, 515⟩, ⟨21056, 1, 4096, 16384, 64, 512⟩, ⟨21056, 2, 4096, 16384, 64, 512⟩, ⟨21057, 1, 4096, 16384, 64, 513⟩,
  ⟨21057, 2, 4096, 16384, 64, 513⟩, ⟨21120, 2, 4096, 16384, 128, 512⟩, ⟨21121, 2, 4096, 16384, 128, 513⟩, ⟨21122, 2, 4096, 16384, 128, 514⟩,
  ⟨21122, 6, 4096, 16384, 2, 640⟩, ⟨21123, 2, 4096, 16384, 128, 515⟩, ⟨21123, 6, 4096, 16384, 2, 641⟩, ⟨21184, 1, 4096, 16384, 64, 640⟩,
  ⟨21184, 2, 4096, 16384, 192, 512⟩, ⟨21185, 1, 4096, 16384, 64, 641⟩, ⟨21185, 2, 4096, 16384, 192, 513⟩, ⟨24585, 10, 1, 8, 16384, 8192⟩,
  ⟨24587, 10, 1, 8, 16384, 8194⟩, ⟨24587, 15, 1, 8, 24576, 2⟩, ⟨24589, 10, 1, 8, 16384, 8196⟩, ⟨24589, 15, 1, 8, 24576, 4⟩,
  ⟨24591, 10, 1, 8, 16384, 8198⟩, ⟨24591, 15, 1, 8, 24576, 6⟩, ⟨24593, 6, 1, 16, 8192, 16384⟩, ⟨24593, 10, 1, 16, 16384, 8192⟩,
  ⟨24594, 10, 2, 16, 16384, 8192⟩, ⟨24595, 10, 3, 16, 16384, 8192⟩, ⟨24597, 6, 1, 16, 8196, 16384⟩, ⟨24597, 10, 1, 16, 16384, 8196⟩
]

theorem rawBlock18_valid : ∀ k : Fin 40, IsValid (rawBlock18 k) := by decide

def rawBlock19 : Fin 40 → PatternCode := ![
  ⟨24597, 15, 1, 16, 24576, 4⟩, ⟨24598, 10, 2, 16, 16384, 8196⟩, ⟨24598, 15, 2, 16, 24576, 4⟩, ⟨24599, 10, 3, 16, 16384, 8196⟩,
  ⟨24599, 15, 3, 16, 24576, 4⟩, ⟨24601, 10, 1, 24, 16384, 8192⟩, ⟨24602, 10, 2, 16, 16384, 8200⟩, ⟨24602, 15, 2, 16, 24576, 8⟩,
  ⟨24603, 10, 3, 24, 16384, 8192⟩, ⟨24605, 10, 1, 24, 16384, 8196⟩, ⟨24605, 15, 1, 24, 24576, 4⟩, ⟨24606, 10, 2, 16, 16384, 8204⟩,
  ⟨24606, 15, 2, 16, 24576, 12⟩, ⟨24607, 10, 3, 24, 16384, 8196⟩, ⟨24607, 15, 3, 24, 24576, 4⟩, ⟨24609, 6, 1, 32, 8192, 16384⟩,
  ⟨24609, 7, 1, 32, 8192, 16384⟩, ⟨24609, 10, 1, 32, 16384, 8192⟩, ⟨24610, 7, 2, 32, 8192, 16384⟩, ⟨24610, 10, 2, 32, 16384, 8192⟩,
  ⟨24611, 7, 3, 32, 8192, 16384⟩, ⟨24611, 10, 3, 32, 16384, 8192⟩, ⟨24612, 10, 4, 32, 16384, 8192⟩, ⟨24613, 10, 5, 32, 16384, 8192⟩,
  ⟨24614, 10, 6, 32, 16384, 8192⟩, ⟨24615, 10, 7, 32, 16384, 8192⟩, ⟨24617, 10, 1, 40, 16384, 8192⟩, ⟨24618, 7, 2, 32, 8200, 16384⟩,
  ⟨24618, 10, 2, 32, 16384, 8200⟩, ⟨24618, 15, 2, 32, 24576, 8⟩, ⟨24619, 10, 3, 40, 16384, 8192⟩, ⟨24620, 10, 4, 32, 16384, 8200⟩,
  ⟨24620, 15, 4, 32, 24576, 8⟩, ⟨24621, 10, 5, 40, 16384, 8192⟩, ⟨24622, 10, 6, 32, 16384, 8200⟩, ⟨24622, 15, 6, 32, 24576, 8⟩,
  ⟨24623, 10, 7, 40, 16384, 8192⟩, ⟨24625, 6, 1, 48, 8192, 16384⟩, ⟨24625, 10, 1, 48, 16384, 8192⟩, ⟨24626, 10, 2, 48, 16384, 8192⟩
]

theorem rawBlock19_valid : ∀ k : Fin 40, IsValid (rawBlock19 k) := by decide

def rawBlock20 : Fin 40 → PatternCode := ![
  ⟨24627, 10, 3, 48, 16384, 8192⟩, ⟨24628, 10, 4, 32, 16384, 8208⟩, ⟨24628, 15, 4, 32, 24576, 16⟩, ⟨24629, 10, 5, 48, 16384, 8192⟩,
  ⟨24630, 10, 6, 48, 16384, 8192⟩, ⟨24631, 10, 7, 48, 16384, 8192⟩, ⟨24633, 10, 1, 56, 16384, 8192⟩, ⟨24634, 10, 2, 48, 16384, 8200⟩,
  ⟨24634, 15, 2, 48, 24576, 8⟩, ⟨24635, 10, 3, 56, 16384, 8192⟩, ⟨24636, 10, 4, 32, 16384, 8216⟩, ⟨24636, 15, 4, 32, 24576, 24⟩,
  ⟨24637, 10, 5, 56, 16384, 8192⟩, ⟨24638, 10, 6, 48, 16384, 8200⟩, ⟨24638, 15, 6, 48, 24576, 8⟩, ⟨24639, 10, 7, 56, 16384, 8192⟩,
  ⟨24641, 4, 64, 8192, 1, 16384⟩, ⟨24641, 5, 64, 8192, 1, 16384⟩, ⟨24641, 11, 64, 8192, 1, 16384⟩, ⟨24645, 4, 64, 8196, 1, 16384⟩,
  ⟨24656, 0, 64, 8192, 16, 16384⟩, ⟨24656, 9, 64, 8192, 16, 16384⟩, ⟨24660, 0, 64, 8196, 16, 16384⟩, ⟨24660, 9, 64, 8196, 16, 16384⟩,
  ⟨24672, 0, 64, 8192, 32, 16384⟩, ⟨24672, 9, 64, 8192, 32, 16384⟩, ⟨24688, 0, 64, 8192, 48, 16384⟩, ⟨24688, 9, 64, 8192, 48, 16384⟩,
  ⟨24705, 5, 128, 8192, 1, 16384⟩, ⟨24705, 11, 128, 8192, 1, 16384⟩, ⟨24706, 5, 128, 8192, 2, 16384⟩, ⟨24706, 11, 128, 8192, 2, 16384⟩,
  ⟨24707, 5, 128, 8192, 3, 16384⟩, ⟨24707, 11, 128, 8192, 3, 16384⟩, ⟨24714, 5, 128, 8200, 2, 16384⟩, ⟨24714, 11, 128, 8200, 2, 16384⟩,
  ⟨24736, 0, 128, 8192, 32, 16384⟩, ⟨24736, 1, 128, 8192, 32, 16384⟩, ⟨24736, 9, 128, 8192, 32, 16384⟩, ⟨24744, 1, 128, 8200, 32, 16384⟩
]

theorem rawBlock20_valid : ∀ k : Fin 40, IsValid (rawBlock20 k) := by decide

def rawBlock21 : Fin 40 → PatternCode := ![
  ⟨24769, 5, 192, 8192, 1, 16384⟩, ⟨24769, 11, 192, 8192, 1, 16384⟩, ⟨24800, 0, 192, 8192, 32, 16384⟩, ⟨24800, 9, 192, 8192, 32, 16384⟩,
  ⟨25098, 11, 8, 512, 2, 24576⟩, ⟨25100, 11, 8, 512, 4, 24576⟩, ⟨25102, 11, 8, 512, 6, 24576⟩, ⟨25104, 6, 16, 512, 8192, 16384⟩,
  ⟨25105, 6, 16, 513, 8192, 16384⟩, ⟨25108, 6, 16, 512, 8196, 16384⟩, ⟨25108, 11, 16, 512, 4, 24576⟩, ⟨25109, 6, 16, 513, 8196, 16384⟩,
  ⟨25116, 11, 24, 512, 4, 24576⟩, ⟨25120, 6, 32, 512, 8192, 16384⟩, ⟨25120, 7, 32, 512, 8192, 16384⟩, ⟨25121, 6, 32, 513, 8192, 16384⟩,
  ⟨25121, 7, 32, 513, 8192, 16384⟩, ⟨25122, 7, 32, 514, 8192, 16384⟩, ⟨25123, 7, 32, 515, 8192, 16384⟩, ⟨25136, 6, 48, 512, 8192, 16384⟩,
  ⟨25137, 6, 48, 513, 8192, 16384⟩, ⟨25152, 4, 64, 8192, 512, 16384⟩, ⟨25152, 5, 64, 8192, 512, 16384⟩, ⟨25153, 4, 64, 8192, 513, 16384⟩,
  ⟨25153, 5, 64, 8192, 513, 16384⟩, ⟨25153, 11, 64, 8192, 1, 16896⟩, ⟨25156, 4, 64, 8196, 512, 16384⟩, ⟨25157, 4, 64, 8196, 513, 16384⟩,
  ⟨25216, 5, 128, 8192, 512, 16384⟩, ⟨25217, 5, 128, 8192, 513, 16384⟩, ⟨25217, 11, 128, 8192, 1, 16896⟩, ⟨25218, 5, 128, 8192, 514, 16384⟩,
  ⟨25218, 11, 128, 8192, 2, 16896⟩, ⟨25219, 5, 128, 8192, 515, 16384⟩, ⟨25219, 11, 128, 8192, 3, 16896⟩, ⟨25226, 11, 640, 8200, 2, 16384⟩,
  ⟨25280, 5, 192, 8192, 512, 16384⟩, ⟨25281, 5, 192, 8192, 513, 16384⟩, ⟨25281, 11, 192, 8192, 1, 16896⟩, ⟨25601, 3, 1024, 16384, 1, 8192⟩
]

theorem rawBlock21_valid : ∀ k : Fin 40, IsValid (rawBlock21 k) := by decide

def rawBlock22 : Fin 40 → PatternCode := ![
  ⟨25601, 4, 1024, 16384, 1, 8192⟩, ⟨25601, 5, 1024, 16384, 1, 8192⟩, ⟨25602, 4, 1024, 16384, 2, 8192⟩, ⟨25602, 5, 1024, 16384, 2, 8192⟩,
  ⟨25603, 3, 1024, 16384, 1, 8194⟩, ⟨25603, 4, 1024, 16384, 3, 8192⟩, ⟨25603, 5, 1024, 16384, 3, 8192⟩, ⟨25604, 5, 1024, 16384, 4, 8192⟩,
  ⟨25605, 3, 1024, 16384, 1, 8196⟩, ⟨25605, 4, 1024, 16384, 1, 8196⟩, ⟨25605, 5, 1024, 16384, 5, 8192⟩, ⟨25606, 4, 1024, 16384, 2, 8196⟩,
  ⟨25606, 5, 1024, 16384, 6, 8192⟩, ⟨25607, 3, 1024, 16384, 1, 8198⟩, ⟨25607, 4, 1024, 16384, 3, 8196⟩, ⟨25607, 5, 1024, 16384, 7, 8192⟩,
  ⟨25608, 0, 1024, 16384, 8, 8192⟩, ⟨25610, 0, 1024, 16384, 8, 8194⟩, ⟨25610, 4, 1024, 16384, 2, 8200⟩, ⟨25610, 5, 1024, 16384, 2, 8200⟩,
  ⟨25612, 0, 1024, 16384, 8, 8196⟩, ⟨25612, 5, 1024, 16384, 4, 8200⟩, ⟨25614, 0, 1024, 16384, 8, 8198⟩, ⟨25614, 4, 1024, 16384, 2, 8204⟩,
  ⟨25614, 5, 1024, 16384, 6, 8200⟩, ⟨25616, 0, 1024, 16384, 16, 8192⟩, ⟨25616, 1, 1024, 16384, 16, 8192⟩, ⟨25620, 0, 1024, 16384, 16, 8196⟩,
  ⟨25620, 1, 1024, 16384, 16, 8196⟩, ⟨25620, 5, 1024, 16384, 4, 8208⟩, ⟨25624, 0, 1024, 16384, 24, 8192⟩, ⟨25624, 1, 1024, 16384, 16, 8200⟩,
  ⟨25628, 0, 1024, 16384, 24, 8196⟩, ⟨25628, 1, 1024, 16384, 16, 8204⟩, ⟨25628, 5, 1024, 16384, 4, 8216⟩, ⟨25632, 0, 1024, 16384, 32, 8192⟩,
  ⟨25632, 1, 1024, 16384, 32, 8192⟩, ⟨25632, 2, 1024, 16384, 32, 8192⟩, ⟨25640, 0, 1024, 16384, 40, 8192⟩, ⟨25640, 1, 1024, 16384, 32, 8200⟩
]

theorem rawBlock22_valid : ∀ k : Fin 40, IsValid (rawBlock22 k) := by decide

def rawBlock23 : Fin 40 → PatternCode := ![
  ⟨25640, 2, 1024, 16384, 32, 8200⟩, ⟨25648, 0, 1024, 16384, 48, 8192⟩, ⟨25648, 1, 1024, 16384, 48, 8192⟩, ⟨25648, 2, 1024, 16384, 32, 8208⟩,
  ⟨25656, 0, 1024, 16384, 56, 8192⟩, ⟨25656, 1, 1024, 16384, 48, 8200⟩, ⟨25656, 2, 1024, 16384, 32, 8216⟩, ⟨26625, 6, 1, 2048, 8192, 16384⟩,
  ⟨26625, 7, 1, 2048, 8192, 16384⟩, ⟨26626, 7, 2, 2048, 8192, 16384⟩, ⟨26627, 7, 3, 2048, 8192, 16384⟩, ⟨26634, 7, 2, 2048, 8200, 16384⟩,
  ⟨26634, 9, 2, 2048, 8, 24576⟩, ⟨26636, 9, 4, 2048, 8, 24576⟩, ⟨26638, 9, 6, 2048, 8, 24576⟩, ⟨26641, 6, 1, 2064, 8192, 16384⟩,
  ⟨26644, 9, 4, 2048, 16, 24576⟩, ⟨26652, 9, 4, 2048, 24, 24576⟩, ⟨26657, 6, 1, 2080, 8192, 16384⟩, ⟨26657, 7, 1, 2080, 8192, 16384⟩,
  ⟨26658, 7, 2, 2080, 8192, 16384⟩, ⟨26659, 7, 3, 2080, 8192, 16384⟩, ⟨26666, 7, 2, 2080, 8200, 16384⟩, ⟨26673, 6, 1, 2096, 8192, 16384⟩,
  ⟨26688, 0, 64, 8192, 2048, 16384⟩, ⟨26704, 0, 64, 8192, 2064, 16384⟩, ⟨26704, 9, 64, 8192, 16, 18432⟩, ⟨26708, 9, 2112, 8196, 16, 16384⟩,
  ⟨26720, 0, 64, 8192, 2080, 16384⟩, ⟨26720, 9, 64, 8192, 32, 18432⟩, ⟨26736, 0, 64, 8192, 2096, 16384⟩, ⟨26736, 9, 64, 8192, 48, 18432⟩,
  ⟨26752, 0, 128, 8192, 2048, 16384⟩, ⟨26752, 1, 128, 8192, 2048, 16384⟩, ⟨26760, 1, 128, 8200, 2048, 16384⟩, ⟨26784, 0, 128, 8192, 2080, 16384⟩,
  ⟨26784, 1, 128, 8192, 2080, 16384⟩, ⟨26784, 9, 128, 8192, 32, 18432⟩, ⟨26792, 1, 128, 8200, 2080, 16384⟩, ⟨26816, 0, 192, 8192, 2048, 16384⟩
]

theorem rawBlock23_valid : ∀ k : Fin 40, IsValid (rawBlock23 k) := by decide

def rawBlock24 : Fin 40 → PatternCode := ![
  ⟨26848, 0, 192, 8192, 2080, 16384⟩, ⟨26848, 9, 192, 8192, 32, 18432⟩, ⟨27137, 6, 1, 2048, 8192, 16896⟩, ⟨27137, 7, 1, 2048, 8192, 16896⟩,
  ⟨27138, 3, 2, 2048, 512, 24576⟩, ⟨27138, 7, 2, 2048, 8192, 16896⟩, ⟨27139, 7, 3, 2048, 8192, 16896⟩, ⟨27140, 3, 4, 2048, 512, 24576⟩,
  ⟨27140, 4, 4, 2048, 512, 24576⟩, ⟨27142, 3, 6, 2048, 512, 24576⟩, ⟨27144, 1, 8, 512, 2048, 24576⟩, ⟨27144, 2, 8, 512, 2048, 24576⟩,
  ⟨27152, 2, 16, 512, 2048, 24576⟩, ⟨27152, 6, 16, 512, 8192, 18432⟩, ⟨27153, 6, 513, 2064, 8192, 16384⟩, ⟨27160, 2, 24, 512, 2048, 24576⟩,
  ⟨27168, 6, 32, 512, 8192, 18432⟩, ⟨27168, 7, 32, 512, 8192, 18432⟩, ⟨27169, 6, 513, 2080, 8192, 16384⟩, ⟨27169, 7, 513, 2080, 8192, 16384⟩,
  ⟨27170, 7, 514, 2080, 8192, 16384⟩, ⟨27171, 7, 515, 2080, 8192, 16384⟩, ⟨27184, 6, 48, 512, 8192, 18432⟩, ⟨27185, 6, 513, 2096, 8192, 16384⟩,
  ⟨27200, 0, 64, 8192, 2048, 16896⟩, ⟨27200, 4, 64, 8192, 512, 18432⟩, ⟨27200, 5, 64, 8192, 512, 18432⟩, ⟨27204, 4, 2112, 8196, 512, 16384⟩,
  ⟨27264, 0, 128, 8192, 2048, 16896⟩, ⟨27264, 1, 128, 8192, 2048, 16896⟩, ⟨27264, 5, 128, 8192, 512, 18432⟩, ⟨27272, 1, 640, 8200, 2048, 16384⟩,
  ⟨27328, 0, 192, 8192, 2048, 16896⟩, ⟨27328, 5, 192, 8192, 512, 18432⟩, ⟨32779, 13, 1, 8, 32768, 2⟩, ⟨32779, 14, 1, 8, 32768, 2⟩,
  ⟨32781, 13, 1, 8, 32768, 4⟩, ⟨32781, 14, 1, 8, 32768, 4⟩, ⟨32783, 13, 1, 8, 32768, 6⟩, ⟨32783, 14, 1, 8, 32768, 6⟩
]

theorem rawBlock24_valid : ∀ k : Fin 40, IsValid (rawBlock24 k) := by decide

def rawBlock25 : Fin 40 → PatternCode := ![
  ⟨32789, 6, 1, 16, 4, 32768⟩, ⟨32789, 13, 1, 16, 32768, 4⟩, ⟨32789, 14, 1, 16, 32768, 4⟩, ⟨32790, 13, 2, 16, 32768, 4⟩,
  ⟨32790, 14, 2, 16, 32768, 4⟩, ⟨32791, 13, 3, 16, 32768, 4⟩, ⟨32791, 14, 3, 16, 32768, 4⟩, ⟨32794, 13, 2, 16, 32768, 8⟩,
  ⟨32794, 14, 2, 16, 32768, 8⟩, ⟨32797, 13, 1, 24, 32768, 4⟩, ⟨32797, 14, 1, 24, 32768, 4⟩, ⟨32798, 13, 2, 16, 32768, 12⟩,
  ⟨32798, 14, 2, 16, 32768, 12⟩, ⟨32799, 13, 3, 24, 32768, 4⟩, ⟨32799, 14, 3, 24, 32768, 4⟩, ⟨32810, 7, 2, 32, 8, 32768⟩,
  ⟨32810, 13, 2, 32, 32768, 8⟩, ⟨32810, 14, 2, 32, 32768, 8⟩, ⟨32812, 13, 4, 32, 32768, 8⟩, ⟨32812, 14, 4, 32, 32768, 8⟩,
  ⟨32814, 13, 6, 32, 32768, 8⟩, ⟨32814, 14, 6, 32, 32768, 8⟩, ⟨32820, 13, 4, 32, 32768, 16⟩, ⟨32820, 14, 4, 32, 32768, 16⟩,
  ⟨32826, 13, 2, 48, 32768, 8⟩, ⟨32826, 14, 2, 48, 32768, 8⟩, ⟨32828, 13, 4, 32, 32768, 24⟩, ⟨32828, 14, 4, 32, 32768, 24⟩,
  ⟨32830, 13, 6, 48, 32768, 8⟩, ⟨32830, 14, 6, 48, 32768, 8⟩, ⟨32835, 9, 2, 64, 32768, 1⟩, ⟨32835, 14, 2, 64, 32768, 1⟩,
  ⟨32837, 4, 4, 64, 1, 32768⟩, ⟨32837, 9, 4, 64, 32768, 1⟩, ⟨32837, 14, 4, 64, 32768, 1⟩, ⟨32839, 9, 6, 64, 32768, 1⟩,
  ⟨32839, 14, 6, 64, 32768, 1⟩, ⟨32849, 2, 1, 16, 64, 32768⟩, ⟨32849, 10, 1, 16, 64, 32768⟩, ⟨32849, 14, 1, 16, 32768, 64⟩
]

theorem rawBlock25_valid : ∀ k : Fin 40, IsValid (rawBlock25 k) := by decide

def rawBlock26 : Fin 40 → PatternCode := ![
  ⟨32852, 0, 4, 64, 16, 32768⟩, ⟨32852, 12, 4, 64, 16, 32768⟩, ⟨32852, 14, 4, 64, 32768, 16⟩, ⟨32856, 11, 8, 64, 32768, 16⟩,
  ⟨32856, 14, 8, 64, 32768, 16⟩, ⟨32860, 14, 12, 64, 32768, 16⟩, ⟨32865, 10, 1, 32, 64, 32768⟩, ⟨32865, 14, 1, 32, 32768, 64⟩,
  ⟨32872, 11, 8, 64, 32768, 32⟩, ⟨32872, 14, 8, 64, 32768, 32⟩, ⟨32881, 10, 1, 48, 64, 32768⟩, ⟨32881, 14, 1, 48, 32768, 64⟩,
  ⟨32884, 14, 4, 96, 32768, 16⟩, ⟨32888, 11, 8, 64, 32768, 48⟩, ⟨32888, 14, 8, 64, 32768, 48⟩, ⟨32892, 14, 12, 96, 32768, 16⟩,
  ⟨32901, 9, 4, 128, 32768, 1⟩, ⟨32901, 14, 4, 128, 32768, 1⟩, ⟨32902, 9, 4, 128, 32768, 2⟩, ⟨32902, 14, 4, 128, 32768, 2⟩,
  ⟨32903, 9, 4, 128, 32768, 3⟩, ⟨32903, 14, 4, 128, 32768, 3⟩, ⟨32906, 5, 8, 128, 2, 32768⟩, ⟨32906, 8, 8, 128, 2, 32768⟩,
  ⟨32906, 14, 8, 128, 32768, 2⟩, ⟨32907, 14, 8, 129, 32768, 2⟩, ⟨32910, 14, 12, 128, 32768, 2⟩, ⟨32911, 14, 12, 129, 32768, 2⟩,
  ⟨32929, 10, 1, 32, 128, 32768⟩, ⟨32929, 14, 1, 32, 32768, 128⟩, ⟨32930, 3, 2, 32, 128, 32768⟩, ⟨32930, 10, 2, 32, 128, 32768⟩,
  ⟨32930, 14, 2, 32, 32768, 128⟩, ⟨32931, 10, 3, 32, 128, 32768⟩, ⟨32931, 14, 3, 32, 32768, 128⟩, ⟨32936, 1, 8, 128, 32, 32768⟩,
  ⟨32936, 11, 8, 128, 32768, 32⟩, ⟨32936, 14, 8, 128, 32768, 32⟩, ⟨32944, 11, 16, 128, 32768, 32⟩, ⟨32944, 14, 16, 128, 32768, 32⟩
]

theorem rawBlock26_valid : ∀ k : Fin 40, IsValid (rawBlock26 k) := by decide

def rawBlock27 : Fin 40 → PatternCode := ![
  ⟨32952, 11, 24, 128, 32768, 32⟩, ⟨32952, 14, 24, 128, 32768, 32⟩, ⟨32962, 9, 2, 64, 32768, 128⟩, ⟨32962, 14, 2, 64, 32768, 128⟩,
  ⟨32963, 9, 2, 64, 32768, 129⟩, ⟨32963, 14, 2, 64, 32768, 129⟩, ⟨32965, 9, 4, 192, 32768, 1⟩, ⟨32965, 14, 4, 192, 32768, 1⟩,
  ⟨32967, 9, 6, 192, 32768, 1⟩, ⟨32967, 14, 6, 192, 32768, 1⟩, ⟨32976, 11, 16, 128, 32768, 64⟩, ⟨32976, 14, 16, 128, 32768, 64⟩,
  ⟨32977, 14, 16, 129, 32768, 64⟩, ⟨32993, 10, 1, 32, 192, 32768⟩, ⟨32993, 14, 1, 32, 32768, 192⟩, ⟨32994, 14, 2, 96, 32768, 128⟩,
  ⟨32995, 14, 3, 96, 32768, 128⟩, ⟨33000, 11, 8, 192, 32768, 32⟩, ⟨33000, 14, 8, 192, 32768, 32⟩, ⟨33008, 11, 16, 128, 32768, 96⟩,
  ⟨33008, 14, 16, 128, 32768, 96⟩, ⟨33009, 14, 48, 129, 32768, 64⟩, ⟨33016, 11, 24, 192, 32768, 32⟩, ⟨33016, 14, 24, 192, 32768, 32⟩,
  ⟨33034, 7, 2, 256, 8, 32768⟩, ⟨33034, 12, 2, 256, 8, 32768⟩, ⟨33036, 12, 4, 256, 8, 32768⟩, ⟨33038, 12, 6, 256, 8, 32768⟩,
  ⟨33044, 12, 4, 256, 16, 32768⟩, ⟨33052, 12, 4, 256, 24, 32768⟩, ⟨33066, 7, 2, 288, 8, 32768⟩, ⟨33089, 10, 1, 256, 64, 32768⟩,
  ⟨33096, 11, 8, 64, 32768, 256⟩, ⟨33105, 10, 1, 272, 64, 32768⟩, ⟨33108, 12, 4, 320, 16, 32768⟩, ⟨33112, 11, 8, 64, 32768, 272⟩,
  ⟨33112, 14, 8, 64, 33024, 16⟩, ⟨33121, 10, 1, 288, 64, 32768⟩, ⟨33128, 11, 8, 64, 32768, 288⟩, ⟨33128, 14, 8, 64, 33024, 32⟩
]

theorem rawBlock27_valid : ∀ k : Fin 40, IsValid (rawBlock27 k) := by decide

def rawBlock28 : Fin 40 → PatternCode := ![
  ⟨33137, 10, 1, 304, 64, 32768⟩, ⟨33144, 11, 8, 64, 32768, 304⟩, ⟨33144, 14, 8, 64, 33024, 48⟩, ⟨33153, 10, 1, 256, 128, 32768⟩,
  ⟨33154, 3, 2, 256, 128, 32768⟩, ⟨33154, 10, 2, 256, 128, 32768⟩, ⟨33155, 10, 3, 256, 128, 32768⟩, ⟨33160, 1, 8, 128, 256, 32768⟩,
  ⟨33160, 11, 8, 128, 32768, 256⟩, ⟨33168, 11, 16, 128, 32768, 256⟩, ⟨33176, 11, 24, 128, 32768, 256⟩, ⟨33185, 10, 1, 288, 128, 32768⟩,
  ⟨33186, 3, 2, 288, 128, 32768⟩, ⟨33186, 10, 2, 288, 128, 32768⟩, ⟨33187, 10, 3, 288, 128, 32768⟩, ⟨33192, 1, 8, 128, 288, 32768⟩,
  ⟨33192, 11, 8, 128, 32768, 288⟩, ⟨33192, 14, 8, 128, 33024, 32⟩, ⟨33200, 11, 16, 128, 32768, 288⟩, ⟨33200, 14, 16, 128, 33024, 32⟩,
  ⟨33208, 11, 24, 128, 32768, 288⟩, ⟨33208, 14, 24, 128, 33024, 32⟩, ⟨33217, 10, 1, 256, 192, 32768⟩, ⟨33224, 11, 8, 192, 32768, 256⟩,
  ⟨33232, 11, 16, 128, 32768, 320⟩, ⟨33232, 14, 16, 128, 33024, 64⟩, ⟨33240, 11, 24, 192, 32768, 256⟩, ⟨33249, 10, 1, 288, 192, 32768⟩,
  ⟨33256, 11, 8, 192, 32768, 288⟩, ⟨33256, 14, 8, 192, 33024, 32⟩, ⟨33264, 11, 16, 128, 32768, 352⟩, ⟨33264, 14, 16, 128, 33024, 96⟩,
  ⟨33272, 11, 24, 192, 32768, 288⟩, ⟨33272, 14, 24, 192, 33024, 32⟩, ⟨33283, 6, 512, 32768, 2, 1⟩, ⟨33285, 6, 512, 32768, 4, 1⟩,
  ⟨33285, 7, 512, 32768, 4, 1⟩, ⟨33286, 7, 512, 32768, 4, 2⟩, ⟨33287, 6, 512, 32768, 6, 1⟩, ⟨33287, 7, 512, 32768, 4, 3⟩
]

theorem rawBlock28_valid : ∀ k : Fin 40, IsValid (rawBlock28 k) := by decide

def rawBlock29 : Fin 40 → PatternCode := ![
  ⟨33345, 1, 512, 32768, 64, 1⟩, ⟨33345, 2, 512, 32768, 64, 1⟩, ⟨33409, 2, 512, 32768, 128, 1⟩, ⟨33410, 2, 512, 32768, 128, 2⟩,
  ⟨33410, 6, 512, 32768, 2, 128⟩, ⟨33411, 2, 512, 32768, 128, 3⟩, ⟨33411, 6, 512, 32768, 2, 129⟩, ⟨33472, 1, 512, 32768, 64, 128⟩,
  ⟨33473, 1, 512, 32768, 64, 129⟩, ⟨33473, 2, 512, 32768, 192, 1⟩, ⟨33801, 13, 1, 8, 32768, 1024⟩, ⟨33803, 13, 1, 8, 32768, 1026⟩,
  ⟨33803, 14, 1, 8, 33792, 2⟩, ⟨33805, 13, 1, 8, 32768, 1028⟩, ⟨33805, 14, 1, 8, 33792, 4⟩, ⟨33807, 13, 1, 8, 32768, 1030⟩,
  ⟨33807, 14, 1, 8, 33792, 6⟩, ⟨33809, 6, 1, 16, 1024, 32768⟩, ⟨33809, 13, 1, 16, 32768, 1024⟩, ⟨33810, 13, 2, 16, 32768, 1024⟩,
  ⟨33811, 13, 3, 16, 32768, 1024⟩, ⟨33813, 6, 1, 16, 1028, 32768⟩, ⟨33813, 13, 1, 16, 32768, 1028⟩, ⟨33813, 14, 1, 16, 33792, 4⟩,
  ⟨33814, 13, 2, 16, 32768, 1028⟩, ⟨33814, 14, 2, 16, 33792, 4⟩, ⟨33815, 13, 3, 16, 32768, 1028⟩, ⟨33815, 14, 3, 16, 33792, 4⟩,
  ⟨33817, 13, 1, 24, 32768, 1024⟩, ⟨33818, 13, 2, 16, 32768, 1032⟩, ⟨33818, 14, 2, 16, 33792, 8⟩, ⟨33819, 13, 3, 24, 32768, 1024⟩,
  ⟨33821, 13, 1, 24, 32768, 1028⟩, ⟨33821, 14, 1, 24, 33792, 4⟩, ⟨33822, 13, 2, 16, 32768, 1036⟩, ⟨33822, 14, 2, 16, 33792, 12⟩,
  ⟨33823, 13, 3, 24, 32768, 1028⟩, ⟨33823, 14, 3, 24, 33792, 4⟩, ⟨33825, 6, 1, 32, 1024, 32768⟩, ⟨33825, 7, 1, 32, 1024, 32768⟩
]

theorem rawBlock29_valid : ∀ k : Fin 40, IsValid (rawBlock29 k) := by decide

def rawBlock30 : Fin 40 → PatternCode := ![
  ⟨33825, 13, 1, 32, 32768, 1024⟩, ⟨33826, 7, 2, 32, 1024, 32768⟩, ⟨33826, 13, 2, 32, 32768, 1024⟩, ⟨33827, 7, 3, 32, 1024, 32768⟩,
  ⟨33827, 13, 3, 32, 32768, 1024⟩, ⟨33828, 13, 4, 32, 32768, 1024⟩, ⟨33829, 13, 5, 32, 32768, 1024⟩, ⟨33830, 13, 6, 32, 32768, 1024⟩,
  ⟨33831, 13, 7, 32, 32768, 1024⟩, ⟨33833, 13, 1, 40, 32768, 1024⟩, ⟨33834, 7, 2, 32, 1032, 32768⟩, ⟨33834, 13, 2, 32, 32768, 1032⟩,
  ⟨33834, 14, 2, 32, 33792, 8⟩, ⟨33835, 13, 3, 40, 32768, 1024⟩, ⟨33836, 13, 4, 32, 32768, 1032⟩, ⟨33836, 14, 4, 32, 33792, 8⟩,
  ⟨33837, 13, 5, 40, 32768, 1024⟩, ⟨33838, 13, 6, 32, 32768, 1032⟩, ⟨33838, 14, 6, 32, 33792, 8⟩, ⟨33839, 13, 7, 40, 32768, 1024⟩,
  ⟨33841, 6, 1, 48, 1024, 32768⟩, ⟨33841, 13, 1, 48, 32768, 1024⟩, ⟨33842, 13, 2, 48, 32768, 1024⟩, ⟨33843, 13, 3, 48, 32768, 1024⟩,
  ⟨33844, 13, 4, 32, 32768, 1040⟩, ⟨33844, 14, 4, 32, 33792, 16⟩, ⟨33845, 13, 5, 48, 32768, 1024⟩, ⟨33846, 13, 6, 48, 32768, 1024⟩,
  ⟨33847, 13, 7, 48, 32768, 1024⟩, ⟨33849, 13, 1, 56, 32768, 1024⟩, ⟨33850, 13, 2, 48, 32768, 1032⟩, ⟨33850, 14, 2, 48, 33792, 8⟩,
  ⟨33851, 13, 3, 56, 32768, 1024⟩, ⟨33852, 13, 4, 32, 32768, 1048⟩, ⟨33852, 14, 4, 32, 33792, 24⟩, ⟨33853, 13, 5, 56, 32768, 1024⟩,
  ⟨33854, 13, 6, 48, 32768, 1032⟩, ⟨33854, 14, 6, 48, 33792, 8⟩, ⟨33855, 13, 7, 56, 32768, 1024⟩, ⟨33857, 4, 64, 1024, 1, 32768⟩
]

theorem rawBlock30_valid : ∀ k : Fin 40, IsValid (rawBlock30 k) := by decide

def rawBlock31 : Fin 40 → PatternCode := ![
  ⟨33857, 5, 64, 1024, 1, 32768⟩, ⟨33857, 8, 64, 1024, 1, 32768⟩, ⟨33861, 4, 64, 1028, 1, 32768⟩, ⟨33872, 0, 64, 1024, 16, 32768⟩,
  ⟨33872, 12, 64, 1024, 16, 32768⟩, ⟨33876, 0, 64, 1028, 16, 32768⟩, ⟨33876, 12, 64, 1028, 16, 32768⟩, ⟨33888, 0, 64, 1024, 32, 32768⟩,
  ⟨33888, 12, 64, 1024, 32, 32768⟩, ⟨33904, 0, 64, 1024, 48, 32768⟩, ⟨33904, 12, 64, 1024, 48, 32768⟩, ⟨33921, 5, 128, 1024, 1, 32768⟩,
  ⟨33921, 8, 128, 1024, 1, 32768⟩, ⟨33922, 5, 128, 1024, 2, 32768⟩, ⟨33922, 8, 128, 1024, 2, 32768⟩, ⟨33923, 5, 128, 1024, 3, 32768⟩,
  ⟨33923, 8, 128, 1024, 3, 32768⟩, ⟨33930, 5, 128, 1032, 2, 32768⟩, ⟨33930, 8, 128, 1032, 2, 32768⟩, ⟨33952, 0, 128, 1024, 32, 32768⟩,
  ⟨33952, 1, 128, 1024, 32, 32768⟩, ⟨33952, 12, 128, 1024, 32, 32768⟩, ⟨33960, 1, 128, 1032, 32, 32768⟩, ⟨33985, 5, 192, 1024, 1, 32768⟩,
  ⟨33985, 8, 192, 1024, 1, 32768⟩, ⟨34016, 0, 192, 1024, 32, 32768⟩, ⟨34016, 12, 192, 1024, 32, 32768⟩, ⟨34049, 6, 1, 256, 1024, 32768⟩,
  ⟨34049, 7, 1, 256, 1024, 32768⟩, ⟨34050, 7, 2, 256, 1024, 32768⟩, ⟨34051, 7, 3, 256, 1024, 32768⟩, ⟨34058, 7, 2, 256, 1032, 32768⟩,
  ⟨34058, 12, 2, 256, 8, 33792⟩, ⟨34060, 12, 4, 256, 8, 33792⟩, ⟨34062, 12, 6, 256, 8, 33792⟩, ⟨34065, 6, 1, 272, 1024, 32768⟩,
  ⟨34068, 12, 4, 256, 16, 33792⟩, ⟨34076, 12, 4, 256, 24, 33792⟩, ⟨34081, 6, 1, 288, 1024, 32768⟩, ⟨34081, 7, 1, 288, 1024, 32768⟩
]

theorem rawBlock31_valid : ∀ k : Fin 40, IsValid (rawBlock31 k) := by decide

def rawBlock32 : Fin 40 → PatternCode := ![
  ⟨34082, 7, 2, 288, 1024, 32768⟩, ⟨34083, 7, 3, 288, 1024, 32768⟩, ⟨34090, 7, 2, 288, 1032, 32768⟩, ⟨34097, 6, 1, 304, 1024, 32768⟩,
  ⟨34112, 0, 64, 1024, 256, 32768⟩, ⟨34128, 0, 64, 1024, 272, 32768⟩, ⟨34128, 12, 64, 1024, 16, 33024⟩, ⟨34132, 12, 320, 1028, 16, 32768⟩,
  ⟨34144, 0, 64, 1024, 288, 32768⟩, ⟨34144, 12, 64, 1024, 32, 33024⟩, ⟨34160, 0, 64, 1024, 304, 32768⟩, ⟨34160, 12, 64, 1024, 48, 33024⟩,
  ⟨34176, 0, 128, 1024, 256, 32768⟩, ⟨34176, 1, 128, 1024, 256, 32768⟩, ⟨34184, 1, 128, 1032, 256, 32768⟩, ⟨34208, 0, 128, 1024, 288, 32768⟩,
  ⟨34208, 1, 128, 1024, 288, 32768⟩, ⟨34208, 12, 128, 1024, 32, 33024⟩, ⟨34216, 1, 128, 1032, 288, 32768⟩, ⟨34240, 0, 192, 1024, 256, 32768⟩,
  ⟨34272, 0, 192, 1024, 288, 32768⟩, ⟨34272, 12, 192, 1024, 32, 33024⟩, ⟨34840, 6, 2048, 32768, 8, 16⟩, ⟨34856, 6, 2048, 32768, 8, 32⟩,
  ⟨34856, 7, 2048, 32768, 8, 32⟩, ⟨34864, 7, 2048, 32768, 16, 32⟩, ⟨34872, 6, 2048, 32768, 8, 48⟩, ⟨34872, 7, 2048, 32768, 24, 32⟩,
  ⟨34896, 3, 2048, 32768, 64, 16⟩, ⟨34896, 7, 2048, 32768, 16, 64⟩, ⟨34912, 3, 2048, 32768, 64, 32⟩, ⟨34928, 3, 2048, 32768, 64, 48⟩,
  ⟨34928, 7, 2048, 32768, 16, 96⟩, ⟨34976, 3, 2048, 32768, 128, 32⟩, ⟨34976, 4, 2048, 32768, 128, 32⟩, ⟨35008, 4, 2048, 32768, 128, 64⟩,
  ⟨35040, 3, 2048, 32768, 192, 32⟩, ⟨35040, 4, 2048, 32768, 128, 96⟩, ⟨35080, 6, 2048, 32768, 8, 256⟩, ⟨35080, 7, 2048, 32768, 8, 256⟩
]

theorem rawBlock32_valid : ∀ k : Fin 40, IsValid (rawBlock32 k) := by decide

def rawBlock33 : Fin 40 → PatternCode := ![
  ⟨35088, 7, 2048, 32768, 16, 256⟩, ⟨35096, 6, 2048, 32768, 8, 272⟩, ⟨35096, 7, 2048, 32768, 24, 256⟩, ⟨35112, 6, 2048, 32768, 8, 288⟩,
  ⟨35112, 7, 2048, 32768, 8, 288⟩, ⟨35120, 7, 2048, 32768, 16, 288⟩, ⟨35128, 6, 2048, 32768, 8, 304⟩, ⟨35128, 7, 2048, 32768, 24, 288⟩,
  ⟨35136, 3, 2048, 32768, 64, 256⟩, ⟨35152, 3, 2048, 32768, 64, 272⟩, ⟨35152, 7, 2048, 32768, 16, 320⟩, ⟨35168, 3, 2048, 32768, 64, 288⟩,
  ⟨35184, 3, 2048, 32768, 64, 304⟩, ⟨35184, 7, 2048, 32768, 16, 352⟩, ⟨35200, 3, 2048, 32768, 128, 256⟩, ⟨35200, 4, 2048, 32768, 128, 256⟩,
  ⟨35232, 3, 2048, 32768, 128, 288⟩, ⟨35232, 4, 2048, 32768, 128, 288⟩, ⟨35264, 3, 2048, 32768, 192, 256⟩, ⟨35264, 4, 2048, 32768, 128, 320⟩,
  ⟨35296, 3, 2048, 32768, 192, 288⟩, ⟨35296, 4, 2048, 32768, 128, 352⟩, ⟨36874, 8, 8, 4096, 2, 32768⟩, ⟨36876, 8, 8, 4096, 4, 32768⟩,
  ⟨36878, 8, 8, 4096, 6, 32768⟩, ⟨36884, 6, 16, 4096, 4, 32768⟩, ⟨36884, 8, 16, 4096, 4, 32768⟩, ⟨36885, 6, 16, 4097, 4, 32768⟩,
  ⟨36892, 8, 24, 4096, 4, 32768⟩, ⟨36930, 9, 2, 64, 32768, 4096⟩, ⟨36931, 9, 2, 64, 32768, 4097⟩, ⟨36931, 14, 2, 64, 36864, 1⟩,
  ⟨36932, 4, 4, 64, 4096, 32768⟩, ⟨36932, 9, 4, 64, 32768, 4096⟩, ⟨36933, 4, 4, 64, 4097, 32768⟩, ⟨36933, 9, 4, 64, 32768, 4097⟩,
  ⟨36933, 14, 4, 64, 36864, 1⟩, ⟨36934, 9, 6, 64, 32768, 4096⟩, ⟨36935, 9, 6, 64, 32768, 4097⟩, ⟨36935, 14, 6, 64, 36864, 1⟩
]

theorem rawBlock33_valid : ∀ k : Fin 40, IsValid (rawBlock33 k) := by decide

def rawBlock34 : Fin 40 → PatternCode := ![
  ⟨36944, 2, 16, 4096, 64, 32768⟩, ⟨36944, 10, 16, 4096, 64, 32768⟩, ⟨36945, 2, 16, 4097, 64, 32768⟩, ⟨36945, 10, 16, 4097, 64, 32768⟩,
  ⟨36960, 10, 32, 4096, 64, 32768⟩, ⟨36961, 10, 32, 4097, 64, 32768⟩, ⟨36976, 10, 48, 4096, 64, 32768⟩, ⟨36977, 10, 48, 4097, 64, 32768⟩,
  ⟨36996, 9, 4, 128, 32768, 4096⟩, ⟨36997, 9, 4, 128, 32768, 4097⟩, ⟨36997, 14, 4, 128, 36864, 1⟩, ⟨36998, 9, 4, 128, 32768, 4098⟩,
  ⟨36998, 14, 4, 128, 36864, 2⟩, ⟨36999, 9, 4, 128, 32768, 4099⟩, ⟨36999, 14, 4, 128, 36864, 3⟩, ⟨37002, 8, 8, 4224, 2, 32768⟩,
  ⟨37024, 10, 32, 4096, 128, 32768⟩, ⟨37025, 10, 32, 4097, 128, 32768⟩, ⟨37026, 10, 32, 4098, 128, 32768⟩, ⟨37027, 10, 32, 4099, 128, 32768⟩,
  ⟨37058, 9, 2, 64, 32768, 4224⟩, ⟨37058, 14, 2, 64, 36864, 128⟩, ⟨37059, 9, 2, 64, 32768, 4225⟩, ⟨37059, 14, 2, 64, 36864, 129⟩,
  ⟨37060, 9, 4, 192, 32768, 4096⟩, ⟨37061, 9, 4, 192, 32768, 4097⟩, ⟨37061, 14, 4, 192, 36864, 1⟩, ⟨37062, 9, 6, 192, 32768, 4096⟩,
  ⟨37063, 9, 6, 192, 32768, 4097⟩, ⟨37063, 14, 6, 192, 36864, 1⟩, ⟨37088, 10, 32, 4096, 192, 32768⟩, ⟨37089, 10, 32, 4097, 192, 32768⟩,
  ⟨37122, 3, 2, 256, 4096, 32768⟩, ⟨37124, 3, 4, 256, 4096, 32768⟩, ⟨37124, 4, 4, 256, 4096, 32768⟩, ⟨37126, 3, 6, 256, 4096, 32768⟩,
  ⟨37128, 1, 8, 4096, 256, 32768⟩, ⟨37128, 2, 8, 4096, 256, 32768⟩, ⟨37136, 2, 16, 4096, 256, 32768⟩, ⟨37144, 2, 24, 4096, 256, 32768⟩
]

theorem rawBlock34_valid : ∀ k : Fin 40, IsValid (rawBlock34 k) := by decide

def rawBlock35 : Fin 40 → PatternCode := ![
  ⟨37185, 10, 1, 256, 64, 36864⟩, ⟨37188, 4, 4, 320, 4096, 32768⟩, ⟨37200, 2, 16, 4096, 320, 32768⟩, ⟨37200, 10, 16, 4096, 64, 33024⟩,
  ⟨37201, 10, 272, 4097, 64, 32768⟩, ⟨37216, 10, 32, 4096, 64, 33024⟩, ⟨37217, 10, 288, 4097, 64, 32768⟩, ⟨37232, 10, 48, 4096, 64, 33024⟩,
  ⟨37233, 10, 304, 4097, 64, 32768⟩, ⟨37249, 10, 1, 256, 128, 36864⟩, ⟨37250, 3, 2, 256, 4224, 32768⟩, ⟨37250, 10, 2, 256, 128, 36864⟩,
  ⟨37251, 10, 3, 256, 128, 36864⟩, ⟨37256, 1, 8, 4224, 256, 32768⟩, ⟨37280, 10, 32, 4096, 128, 33024⟩, ⟨37281, 10, 288, 4097, 128, 32768⟩,
  ⟨37282, 10, 288, 4098, 128, 32768⟩, ⟨37283, 10, 288, 4099, 128, 32768⟩, ⟨37313, 10, 1, 256, 192, 36864⟩, ⟨37344, 10, 32, 4096, 192, 33024⟩,
  ⟨37345, 10, 288, 4097, 192, 32768⟩, ⟨37378, 6, 512, 32768, 2, 4096⟩, ⟨37379, 6, 512, 32768, 2, 4097⟩, ⟨37380, 6, 512, 32768, 4, 4096⟩,
  ⟨37380, 7, 512, 32768, 4, 4096⟩, ⟨37381, 6, 512, 32768, 4, 4097⟩, ⟨37381, 7, 512, 32768, 4, 4097⟩, ⟨37382, 6, 512, 32768, 6, 4096⟩,
  ⟨37382, 7, 512, 32768, 4, 4098⟩, ⟨37383, 6, 512, 32768, 6, 4097⟩, ⟨37383, 7, 512, 32768, 4, 4099⟩, ⟨37440, 1, 512, 32768, 64, 4096⟩,
  ⟨37440, 2, 512, 32768, 64, 4096⟩, ⟨37441, 1, 512, 32768, 64, 4097⟩, ⟨37441, 2, 512, 32768, 64, 4097⟩, ⟨37504, 2, 512, 32768, 128, 4096⟩,
  ⟨37505, 2, 512, 32768, 128, 4097⟩, ⟨37506, 2, 512, 32768, 128, 4098⟩, ⟨37506, 6, 512, 32768, 2, 4224⟩, ⟨37507, 2, 512, 32768, 128, 4099⟩
]

theorem rawBlock35_valid : ∀ k : Fin 40, IsValid (rawBlock35 k) := by decide

def rawBlock36 : Fin 40 → PatternCode := ![
  ⟨37507, 6, 512, 32768, 2, 4225⟩, ⟨37568, 1, 512, 32768, 64, 4224⟩, ⟨37568, 2, 512, 32768, 192, 4096⟩, ⟨37569, 1, 512, 32768, 64, 4225⟩,
  ⟨37569, 2, 512, 32768, 192, 4097⟩, ⟨37898, 8, 8, 4096, 2, 33792⟩, ⟨37900, 8, 8, 4096, 4, 33792⟩, ⟨37902, 8, 8, 4096, 6, 33792⟩,
  ⟨37904, 6, 16, 4096, 1024, 32768⟩, ⟨37905, 6, 16, 4097, 1024, 32768⟩, ⟨37908, 6, 16, 4096, 1028, 32768⟩, ⟨37908, 8, 16, 4096, 4, 33792⟩,
  ⟨37909, 6, 16, 4097, 1028, 32768⟩, ⟨37916, 8, 24, 4096, 4, 33792⟩, ⟨37920, 6, 32, 4096, 1024, 32768⟩, ⟨37920, 7, 32, 4096, 1024, 32768⟩,
  ⟨37921, 6, 32, 4097, 1024, 32768⟩, ⟨37921, 7, 32, 4097, 1024, 32768⟩, ⟨37922, 7, 32, 4098, 1024, 32768⟩, ⟨37923, 7, 32, 4099, 1024, 32768⟩,
  ⟨37936, 6, 48, 4096, 1024, 32768⟩, ⟨37937, 6, 48, 4097, 1024, 32768⟩, ⟨37952, 4, 64, 1024, 4096, 32768⟩, ⟨37952, 5, 64, 1024, 4096, 32768⟩,
  ⟨37953, 4, 64, 1024, 4097, 32768⟩, ⟨37953, 5, 64, 1024, 4097, 32768⟩, ⟨37953, 8, 64, 1024, 1, 36864⟩, ⟨37956, 4, 64, 1028, 4096, 32768⟩,
  ⟨37957, 4, 64, 1028, 4097, 32768⟩, ⟨38016, 5, 128, 1024, 4096, 32768⟩, ⟨38017, 5, 128, 1024, 4097, 32768⟩, ⟨38017, 8, 128, 1024, 1, 36864⟩,
  ⟨38018, 5, 128, 1024, 4098, 32768⟩, ⟨38018, 8, 128, 1024, 2, 36864⟩, ⟨38019, 5, 128, 1024, 4099, 32768⟩, ⟨38019, 8, 128, 1024, 3, 36864⟩,
  ⟨38026, 8, 1032, 4224, 2, 32768⟩, ⟨38080, 5, 192, 1024, 4096, 32768⟩, ⟨38081, 5, 192, 1024, 4097, 32768⟩, ⟨38081, 8, 192, 1024, 1, 36864⟩
]

theorem rawBlock36_valid : ∀ k : Fin 40, IsValid (rawBlock36 k) := by decide

def rawBlock37 : Fin 40 → PatternCode := ![
  ⟨38145, 6, 1, 256, 1024, 36864⟩, ⟨38145, 7, 1, 256, 1024, 36864⟩, ⟨38146, 3, 2, 256, 4096, 33792⟩, ⟨38146, 7, 2, 256, 1024, 36864⟩,
  ⟨38147, 7, 3, 256, 1024, 36864⟩, ⟨38148, 3, 4, 256, 4096, 33792⟩, ⟨38148, 4, 4, 256, 4096, 33792⟩, ⟨38150, 3, 6, 256, 4096, 33792⟩,
  ⟨38152, 1, 8, 4096, 256, 33792⟩, ⟨38152, 2, 8, 4096, 256, 33792⟩, ⟨38160, 2, 16, 4096, 256, 33792⟩, ⟨38160, 6, 16, 4096, 1024, 33024⟩,
  ⟨38161, 6, 272, 4097, 1024, 32768⟩, ⟨38168, 2, 24, 4096, 256, 33792⟩, ⟨38176, 6, 32, 4096, 1024, 33024⟩, ⟨38176, 7, 32, 4096, 1024, 33024⟩,
  ⟨38177, 6, 288, 4097, 1024, 32768⟩, ⟨38177, 7, 288, 4097, 1024, 32768⟩, ⟨38178, 7, 288, 4098, 1024, 32768⟩, ⟨38179, 7, 288, 4099, 1024, 32768⟩,
  ⟨38192, 6, 48, 4096, 1024, 33024⟩, ⟨38193, 6, 304, 4097, 1024, 32768⟩, ⟨38208, 0, 64, 1024, 256, 36864⟩, ⟨38208, 4, 64, 1024, 4096, 33024⟩,
  ⟨38208, 5, 64, 1024, 4096, 33024⟩, ⟨38212, 4, 320, 1028, 4096, 32768⟩, ⟨38272, 0, 128, 1024, 256, 36864⟩, ⟨38272, 1, 128, 1024, 256, 36864⟩,
  ⟨38272, 5, 128, 1024, 4096, 33024⟩, ⟨38280, 1, 1032, 4224, 256, 32768⟩, ⟨38336, 0, 192, 1024, 256, 36864⟩, ⟨38336, 5, 192, 1024, 4096, 33024⟩,
  ⟨40963, 3, 8192, 32768, 1, 2⟩, ⟨40965, 3, 8192, 32768, 1, 4⟩, ⟨40965, 4, 8192, 32768, 1, 4⟩, ⟨40966, 4, 8192, 32768, 2, 4⟩,
  ⟨40967, 3, 8192, 32768, 1, 6⟩, ⟨40967, 4, 8192, 32768, 3, 4⟩, ⟨40970, 0, 8192, 32768, 8, 2⟩, ⟨40970, 4, 8192, 32768, 2, 8⟩
]

theorem rawBlock37_valid : ∀ k : Fin 40, IsValid (rawBlock37 k) := by decide

def rawBlock38 : Fin 40 → PatternCode := ![
  ⟨40970, 5, 8192, 32768, 2, 8⟩, ⟨40972, 0, 8192, 32768, 8, 4⟩, ⟨40972, 5, 8192, 32768, 4, 8⟩, ⟨40974, 0, 8192, 32768, 8, 6⟩,
  ⟨40974, 4, 8192, 32768, 2, 12⟩, ⟨40974, 5, 8192, 32768, 6, 8⟩, ⟨40980, 0, 8192, 32768, 16, 4⟩, ⟨40980, 1, 8192, 32768, 16, 4⟩,
  ⟨40980, 5, 8192, 32768, 4, 16⟩, ⟨40984, 1, 8192, 32768, 16, 8⟩, ⟨40988, 0, 8192, 32768, 24, 4⟩, ⟨40988, 1, 8192, 32768, 16, 12⟩,
  ⟨40988, 5, 8192, 32768, 4, 24⟩, ⟨41000, 1, 8192, 32768, 32, 8⟩, ⟨41000, 2, 8192, 32768, 32, 8⟩, ⟨41008, 2, 8192, 32768, 32, 16⟩,
  ⟨41016, 1, 8192, 32768, 48, 8⟩, ⟨41016, 2, 8192, 32768, 32, 24⟩, ⟨41985, 3, 8192, 32768, 1, 1024⟩, ⟨41985, 4, 8192, 32768, 1, 1024⟩,
  ⟨41985, 5, 8192, 32768, 1, 1024⟩, ⟨41986, 4, 8192, 32768, 2, 1024⟩, ⟨41986, 5, 8192, 32768, 2, 1024⟩, ⟨41987, 3, 8192, 32768, 1, 1026⟩,
  ⟨41987, 4, 8192, 32768, 3, 1024⟩, ⟨41987, 5, 8192, 32768, 3, 1024⟩, ⟨41988, 5, 8192, 32768, 4, 1024⟩, ⟨41989, 3, 8192, 32768, 1, 1028⟩,
  ⟨41989, 4, 8192, 32768, 1, 1028⟩, ⟨41989, 5, 8192, 32768, 5, 1024⟩, ⟨41990, 4, 8192, 32768, 2, 1028⟩, ⟨41990, 5, 8192, 32768, 6, 1024⟩,
  ⟨41991, 3, 8192, 32768, 1, 1030⟩, ⟨41991, 4, 8192, 32768, 3, 1028⟩, ⟨41991, 5, 8192, 32768, 7, 1024⟩, ⟨41992, 0, 8192, 32768, 8, 1024⟩,
  ⟨41994, 0, 8192, 32768, 8, 1026⟩, ⟨41994, 4, 8192, 32768, 2, 1032⟩, ⟨41994, 5, 8192, 32768, 2, 1032⟩, ⟨41996, 0, 8192, 32768, 8, 1028⟩
]

theorem rawBlock38_valid : ∀ k : Fin 40, IsValid (rawBlock38 k) := by decide

def rawBlock39 : Fin 40 → PatternCode := ![
  ⟨41996, 5, 8192, 32768, 4, 1032⟩, ⟨41998, 0, 8192, 32768, 8, 1030⟩, ⟨41998, 4, 8192, 32768, 2, 1036⟩, ⟨41998, 5, 8192, 32768, 6, 1032⟩,
  ⟨42000, 0, 8192, 32768, 16, 1024⟩, ⟨42000, 1, 8192, 32768, 16, 1024⟩, ⟨42004, 0, 8192, 32768, 16, 1028⟩, ⟨42004, 1, 8192, 32768, 16, 1028⟩,
  ⟨42004, 5, 8192, 32768, 4, 1040⟩, ⟨42008, 0, 8192, 32768, 24, 1024⟩, ⟨42008, 1, 8192, 32768, 16, 1032⟩, ⟨42012, 0, 8192, 32768, 24, 1028⟩,
  ⟨42012, 1, 8192, 32768, 16, 1036⟩, ⟨42012, 5, 8192, 32768, 4, 1048⟩, ⟨42016, 0, 8192, 32768, 32, 1024⟩, ⟨42016, 1, 8192, 32768, 32, 1024⟩,
  ⟨42016, 2, 8192, 32768, 32, 1024⟩, ⟨42024, 0, 8192, 32768, 40, 1024⟩, ⟨42024, 1, 8192, 32768, 32, 1032⟩, ⟨42024, 2, 8192, 32768, 32, 1032⟩,
  ⟨42032, 0, 8192, 32768, 48, 1024⟩, ⟨42032, 1, 8192, 32768, 48, 1024⟩, ⟨42032, 2, 8192, 32768, 32, 1040⟩, ⟨42040, 0, 8192, 32768, 56, 1024⟩,
  ⟨42040, 1, 8192, 32768, 48, 1032⟩, ⟨42040, 2, 8192, 32768, 32, 1048⟩, ⟨49155, 3, 16384, 32768, 1, 2⟩, ⟨49155, 6, 16384, 32768, 2, 1⟩,
  ⟨49157, 3, 16384, 32768, 1, 4⟩, ⟨49157, 4, 16384, 32768, 1, 4⟩, ⟨49157, 6, 16384, 32768, 4, 1⟩, ⟨49157, 7, 16384, 32768, 4, 1⟩,
  ⟨49158, 4, 16384, 32768, 2, 4⟩, ⟨49158, 7, 16384, 32768, 4, 2⟩, ⟨49159, 3, 16384, 32768, 1, 6⟩, ⟨49159, 4, 16384, 32768, 3, 4⟩,
  ⟨49159, 6, 16384, 32768, 6, 1⟩, ⟨49159, 7, 16384, 32768, 4, 3⟩, ⟨49162, 0, 16384, 32768, 8, 2⟩, ⟨49162, 4, 16384, 32768, 2, 8⟩
]

theorem rawBlock39_valid : ∀ k : Fin 40, IsValid (rawBlock39 k) := by decide

def rawBlock40 : Fin 40 → PatternCode := ![
  ⟨49162, 5, 16384, 32768, 2, 8⟩, ⟨49162, 7, 16384, 32768, 8, 2⟩, ⟨49164, 0, 16384, 32768, 8, 4⟩, ⟨49164, 5, 16384, 32768, 4, 8⟩,
  ⟨49166, 0, 16384, 32768, 8, 6⟩, ⟨49166, 4, 16384, 32768, 2, 12⟩, ⟨49166, 5, 16384, 32768, 6, 8⟩, ⟨49166, 7, 16384, 32768, 12, 2⟩,
  ⟨49172, 0, 16384, 32768, 16, 4⟩, ⟨49172, 1, 16384, 32768, 16, 4⟩, ⟨49172, 5, 16384, 32768, 4, 16⟩, ⟨49172, 6, 16384, 32768, 4, 16⟩,
  ⟨49176, 1, 16384, 32768, 16, 8⟩, ⟨49176, 6, 16384, 32768, 8, 16⟩, ⟨49180, 0, 16384, 32768, 24, 4⟩, ⟨49180, 1, 16384, 32768, 16, 12⟩,
  ⟨49180, 5, 16384, 32768, 4, 24⟩, ⟨49180, 6, 16384, 32768, 12, 16⟩, ⟨49192, 1, 16384, 32768, 32, 8⟩, ⟨49192, 2, 16384, 32768, 32, 8⟩,
  ⟨49192, 6, 16384, 32768, 8, 32⟩, ⟨49192, 7, 16384, 32768, 8, 32⟩, ⟨49200, 2, 16384, 32768, 32, 16⟩, ⟨49200, 7, 16384, 32768, 16, 32⟩,
  ⟨49208, 1, 16384, 32768, 48, 8⟩, ⟨49208, 2, 16384, 32768, 32, 24⟩, ⟨49208, 6, 16384, 32768, 8, 48⟩, ⟨49208, 7, 16384, 32768, 24, 32⟩,
  ⟨49217, 1, 16384, 32768, 64, 1⟩, ⟨49217, 2, 16384, 32768, 64, 1⟩, ⟨49217, 4, 16384, 32768, 1, 64⟩, ⟨49217, 5, 16384, 32768, 1, 64⟩,
  ⟨49232, 0, 16384, 32768, 16, 64⟩, ⟨49232, 2, 16384, 32768, 64, 16⟩, ⟨49232, 3, 16384, 32768, 64, 16⟩, ⟨49232, 7, 16384, 32768, 16, 64⟩,
  ⟨49248, 0, 16384, 32768, 32, 64⟩, ⟨49248, 3, 16384, 32768, 64, 32⟩, ⟨49264, 0, 16384, 32768, 48, 64⟩, ⟨49264, 2, 16384, 32768, 96, 16⟩
]

theorem rawBlock40_valid : ∀ k : Fin 40, IsValid (rawBlock40 k) := by decide

def rawBlock41 : Fin 40 → PatternCode := ![
  ⟨49264, 3, 16384, 32768, 64, 48⟩, ⟨49264, 7, 16384, 32768, 16, 96⟩, ⟨49281, 2, 16384, 32768, 128, 1⟩, ⟨49281, 5, 16384, 32768, 1, 128⟩,
  ⟨49282, 2, 16384, 32768, 128, 2⟩, ⟨49282, 3, 16384, 32768, 128, 2⟩, ⟨49282, 5, 16384, 32768, 2, 128⟩, ⟨49282, 6, 16384, 32768, 2, 128⟩,
  ⟨49283, 2, 16384, 32768, 128, 3⟩, ⟨49283, 3, 16384, 32768, 129, 2⟩, ⟨49283, 5, 16384, 32768, 3, 128⟩, ⟨49283, 6, 16384, 32768, 2, 129⟩,
  ⟨49312, 0, 16384, 32768, 32, 128⟩, ⟨49312, 1, 16384, 32768, 32, 128⟩, ⟨49312, 3, 16384, 32768, 128, 32⟩, ⟨49312, 4, 16384, 32768, 128, 32⟩,
  ⟨49344, 1, 16384, 32768, 64, 128⟩, ⟨49344, 4, 16384, 32768, 128, 64⟩, ⟨49345, 1, 16384, 32768, 64, 129⟩, ⟨49345, 2, 16384, 32768, 192, 1⟩,
  ⟨49345, 4, 16384, 32768, 129, 64⟩, ⟨49345, 5, 16384, 32768, 1, 192⟩, ⟨49376, 0, 16384, 32768, 32, 192⟩, ⟨49376, 1, 16384, 32768, 96, 128⟩,
  ⟨49376, 3, 16384, 32768, 192, 32⟩, ⟨49376, 4, 16384, 32768, 128, 96⟩, ⟨49432, 6, 16384, 33024, 8, 16⟩, ⟨49448, 6, 16384, 33024, 8, 32⟩,
  ⟨49448, 7, 16384, 33024, 8, 32⟩, ⟨49456, 7, 16384, 33024, 16, 32⟩, ⟨49464, 6, 16384, 33024, 8, 48⟩, ⟨49464, 7, 16384, 33024, 24, 32⟩,
  ⟨49488, 3, 16384, 33024, 64, 16⟩, ⟨49488, 7, 16384, 33024, 16, 64⟩, ⟨49504, 3, 16384, 33024, 64, 32⟩, ⟨49520, 3, 16384, 33024, 64, 48⟩,
  ⟨49520, 7, 16384, 33024, 16, 96⟩, ⟨49568, 3, 16384, 33024, 128, 32⟩, ⟨49568, 4, 16384, 33024, 128, 32⟩, ⟨49600, 4, 16384, 33024, 128, 64⟩
]

theorem rawBlock41_valid : ∀ k : Fin 40, IsValid (rawBlock41 k) := by decide

def rawBlock42 : Fin 40 → PatternCode := ![
  ⟨49632, 3, 16384, 33024, 192, 32⟩, ⟨49632, 4, 16384, 33024, 128, 96⟩, ⟨49667, 6, 16896, 32768, 2, 1⟩, ⟨49669, 6, 16896, 32768, 4, 1⟩,
  ⟨49669, 7, 16896, 32768, 4, 1⟩, ⟨49670, 7, 16896, 32768, 4, 2⟩, ⟨49671, 6, 16896, 32768, 6, 1⟩, ⟨49671, 7, 16896, 32768, 4, 3⟩,
  ⟨49729, 1, 16896, 32768, 64, 1⟩, ⟨49729, 2, 16896, 32768, 64, 1⟩, ⟨49793, 2, 16896, 32768, 128, 1⟩, ⟨49794, 2, 16896, 32768, 128, 2⟩,
  ⟨49794, 6, 16896, 32768, 2, 128⟩, ⟨49795, 2, 16896, 32768, 128, 3⟩, ⟨49795, 6, 16896, 32768, 2, 129⟩, ⟨49856, 1, 16896, 32768, 64, 128⟩,
  ⟨49857, 1, 16896, 32768, 64, 129⟩, ⟨49857, 2, 16896, 32768, 192, 1⟩, ⟨50179, 3, 16384, 33792, 1, 2⟩, ⟨50181, 3, 16384, 33792, 1, 4⟩,
  ⟨50181, 4, 16384, 33792, 1, 4⟩, ⟨50182, 4, 16384, 33792, 2, 4⟩, ⟨50183, 3, 16384, 33792, 1, 6⟩, ⟨50183, 4, 16384, 33792, 3, 4⟩,
  ⟨50186, 0, 16384, 33792, 8, 2⟩, ⟨50186, 4, 16384, 33792, 2, 8⟩, ⟨50186, 5, 16384, 33792, 2, 8⟩, ⟨50188, 0, 16384, 33792, 8, 4⟩,
  ⟨50188, 5, 16384, 33792, 4, 8⟩, ⟨50190, 0, 16384, 33792, 8, 6⟩, ⟨50190, 4, 16384, 33792, 2, 12⟩, ⟨50190, 5, 16384, 33792, 6, 8⟩,
  ⟨50196, 0, 16384, 33792, 16, 4⟩, ⟨50196, 1, 16384, 33792, 16, 4⟩, ⟨50196, 5, 16384, 33792, 4, 16⟩, ⟨50200, 1, 16384, 33792, 16, 8⟩,
  ⟨50204, 0, 16384, 33792, 24, 4⟩, ⟨50204, 1, 16384, 33792, 16, 12⟩, ⟨50204, 5, 16384, 33792, 4, 24⟩, ⟨50216, 1, 16384, 33792, 32, 8⟩
]

theorem rawBlock42_valid : ∀ k : Fin 40, IsValid (rawBlock42 k) := by decide

def rawBlock43 : Fin 40 → PatternCode := ![
  ⟨50216, 2, 16384, 33792, 32, 8⟩, ⟨50224, 2, 16384, 33792, 32, 16⟩, ⟨50232, 1, 16384, 33792, 48, 8⟩, ⟨50232, 2, 16384, 33792, 32, 24⟩,
  ⟨51224, 6, 18432, 32768, 8, 16⟩, ⟨51240, 6, 18432, 32768, 8, 32⟩, ⟨51240, 7, 18432, 32768, 8, 32⟩, ⟨51248, 7, 18432, 32768, 16, 32⟩,
  ⟨51256, 6, 18432, 32768, 8, 48⟩, ⟨51256, 7, 18432, 32768, 24, 32⟩, ⟨51280, 3, 18432, 32768, 64, 16⟩, ⟨51280, 7, 18432, 32768, 16, 64⟩,
  ⟨51296, 3, 18432, 32768, 64, 32⟩, ⟨51312, 3, 18432, 32768, 64, 48⟩, ⟨51312, 7, 18432, 32768, 16, 96⟩, ⟨51360, 3, 18432, 32768, 128, 32⟩,
  ⟨51360, 4, 18432, 32768, 128, 32⟩, ⟨51392, 4, 18432, 32768, 128, 64⟩, ⟨51424, 3, 18432, 32768, 192, 32⟩, ⟨51424, 4, 18432, 32768, 128, 96⟩,
  ⟨51480, 6, 18432, 33024, 8, 16⟩, ⟨51496, 6, 18432, 33024, 8, 32⟩, ⟨51496, 7, 18432, 33024, 8, 32⟩, ⟨51504, 7, 18432, 33024, 16, 32⟩,
  ⟨51512, 6, 18432, 33024, 8, 48⟩, ⟨51512, 7, 18432, 33024, 24, 32⟩, ⟨51536, 3, 18432, 33024, 64, 16⟩, ⟨51536, 7, 18432, 33024, 16, 64⟩,
  ⟨51552, 3, 18432, 33024, 64, 32⟩, ⟨51568, 3, 18432, 33024, 64, 48⟩, ⟨51568, 7, 18432, 33024, 16, 96⟩, ⟨51616, 3, 18432, 33024, 128, 32⟩,
  ⟨51616, 4, 18432, 33024, 128, 32⟩, ⟨51648, 4, 18432, 33024, 128, 64⟩, ⟨51680, 3, 18432, 33024, 192, 32⟩, ⟨51680, 4, 18432, 33024, 128, 96⟩,
  ⟨53251, 6, 16384, 36864, 2, 1⟩, ⟨53253, 6, 16384, 36864, 4, 1⟩, ⟨53253, 7, 16384, 36864, 4, 1⟩, ⟨53254, 7, 16384, 36864, 4, 2⟩
]

theorem rawBlock43_valid : ∀ k : Fin 40, IsValid (rawBlock43 k) := by decide

def rawBlock44 : Fin 40 → PatternCode := ![
  ⟨53255, 6, 16384, 36864, 6, 1⟩, ⟨53255, 7, 16384, 36864, 4, 3⟩, ⟨53313, 1, 16384, 36864, 64, 1⟩, ⟨53313, 2, 16384, 36864, 64, 1⟩,
  ⟨53377, 2, 16384, 36864, 128, 1⟩, ⟨53378, 2, 16384, 36864, 128, 2⟩, ⟨53378, 6, 16384, 36864, 2, 128⟩, ⟨53379, 2, 16384, 36864, 128, 3⟩,
  ⟨53379, 6, 16384, 36864, 2, 129⟩, ⟨53440, 1, 16384, 36864, 64, 128⟩, ⟨53441, 1, 16384, 36864, 64, 129⟩, ⟨53441, 2, 16384, 36864, 192, 1⟩,
  ⟨53763, 6, 16896, 36864, 2, 1⟩, ⟨53765, 6, 16896, 36864, 4, 1⟩, ⟨53765, 7, 16896, 36864, 4, 1⟩, ⟨53766, 7, 16896, 36864, 4, 2⟩,
  ⟨53767, 6, 16896, 36864, 6, 1⟩, ⟨53767, 7, 16896, 36864, 4, 3⟩, ⟨53825, 1, 16896, 36864, 64, 1⟩, ⟨53825, 2, 16896, 36864, 64, 1⟩,
  ⟨53889, 2, 16896, 36864, 128, 1⟩, ⟨53890, 2, 16896, 36864, 128, 2⟩, ⟨53890, 6, 16896, 36864, 2, 128⟩, ⟨53891, 2, 16896, 36864, 128, 3⟩,
  ⟨53891, 6, 16896, 36864, 2, 129⟩, ⟨53952, 1, 16896, 36864, 64, 128⟩, ⟨53953, 1, 16896, 36864, 64, 129⟩, ⟨53953, 2, 16896, 36864, 192, 1⟩,
  ⟨57347, 3, 24576, 32768, 1, 2⟩, ⟨57349, 3, 24576, 32768, 1, 4⟩, ⟨57349, 4, 24576, 32768, 1, 4⟩, ⟨57350, 4, 24576, 32768, 2, 4⟩,
  ⟨57351, 3, 24576, 32768, 1, 6⟩, ⟨57351, 4, 24576, 32768, 3, 4⟩, ⟨57354, 0, 24576, 32768, 8, 2⟩, ⟨57354, 4, 24576, 32768, 2, 8⟩,
  ⟨57354, 5, 24576, 32768, 2, 8⟩, ⟨57356, 0, 24576, 32768, 8, 4⟩, ⟨57356, 5, 24576, 32768, 4, 8⟩, ⟨57358, 0, 24576, 32768, 8, 6⟩
]

theorem rawBlock44_valid : ∀ k : Fin 40, IsValid (rawBlock44 k) := by decide

def rawBlock45 : Fin 40 → PatternCode := ![
  ⟨57358, 4, 24576, 32768, 2, 12⟩, ⟨57358, 5, 24576, 32768, 6, 8⟩, ⟨57364, 0, 24576, 32768, 16, 4⟩, ⟨57364, 1, 24576, 32768, 16, 4⟩,
  ⟨57364, 5, 24576, 32768, 4, 16⟩, ⟨57368, 1, 24576, 32768, 16, 8⟩, ⟨57372, 0, 24576, 32768, 24, 4⟩, ⟨57372, 1, 24576, 32768, 16, 12⟩,
  ⟨57372, 5, 24576, 32768, 4, 24⟩, ⟨57384, 1, 24576, 32768, 32, 8⟩, ⟨57384, 2, 24576, 32768, 32, 8⟩, ⟨57392, 2, 24576, 32768, 32, 16⟩,
  ⟨57400, 1, 24576, 32768, 48, 8⟩, ⟨57400, 2, 24576, 32768, 32, 24⟩, ⟨58371, 3, 24576, 33792, 1, 2⟩, ⟨58373, 3, 24576, 33792, 1, 4⟩,
  ⟨58373, 4, 24576, 33792, 1, 4⟩, ⟨58374, 4, 24576, 33792, 2, 4⟩, ⟨58375, 3, 24576, 33792, 1, 6⟩, ⟨58375, 4, 24576, 33792, 3, 4⟩,
  ⟨58378, 0, 24576, 33792, 8, 2⟩, ⟨58378, 4, 24576, 33792, 2, 8⟩, ⟨58378, 5, 24576, 33792, 2, 8⟩, ⟨58380, 0, 24576, 33792, 8, 4⟩,
  ⟨58380, 5, 24576, 33792, 4, 8⟩, ⟨58382, 0, 24576, 33792, 8, 6⟩, ⟨58382, 4, 24576, 33792, 2, 12⟩, ⟨58382, 5, 24576, 33792, 6, 8⟩,
  ⟨58388, 0, 24576, 33792, 16, 4⟩, ⟨58388, 1, 24576, 33792, 16, 4⟩, ⟨58388, 5, 24576, 33792, 4, 16⟩, ⟨58392, 1, 24576, 33792, 16, 8⟩,
  ⟨58396, 0, 24576, 33792, 24, 4⟩, ⟨58396, 1, 24576, 33792, 16, 12⟩, ⟨58396, 5, 24576, 33792, 4, 24⟩, ⟨58408, 1, 24576, 33792, 32, 8⟩,
  ⟨58408, 2, 24576, 33792, 32, 8⟩, ⟨58416, 2, 24576, 33792, 32, 16⟩, ⟨58424, 1, 24576, 33792, 48, 8⟩, ⟨58424, 2, 24576, 33792, 32, 24⟩
]

theorem rawBlock45_valid : ∀ k : Fin 40, IsValid (rawBlock45 k) := by decide

def rawBlocks : Fin 46 → (Fin 40 → PatternCode) := ![
  rawBlock00, rawBlock01, rawBlock02, rawBlock03, rawBlock04, rawBlock05, rawBlock06, rawBlock07, rawBlock08, rawBlock09, rawBlock10, rawBlock11, rawBlock12, rawBlock13, rawBlock14, rawBlock15, rawBlock16, rawBlock17, rawBlock18, rawBlock19, rawBlock20, rawBlock21, rawBlock22, rawBlock23, rawBlock24, rawBlock25, rawBlock26, rawBlock27, rawBlock28, rawBlock29, rawBlock30, rawBlock31, rawBlock32, rawBlock33, rawBlock34, rawBlock35, rawBlock36, rawBlock37, rawBlock38, rawBlock39, rawBlock40, rawBlock41, rawBlock42, rawBlock43, rawBlock44, rawBlock45]

theorem rawBlocks_valid (b : Fin 46) (k : Fin 40) :
    IsValid (rawBlocks b k) := by
  fin_cases b
  · exact rawBlock00_valid k
  · exact rawBlock01_valid k
  · exact rawBlock02_valid k
  · exact rawBlock03_valid k
  · exact rawBlock04_valid k
  · exact rawBlock05_valid k
  · exact rawBlock06_valid k
  · exact rawBlock07_valid k
  · exact rawBlock08_valid k
  · exact rawBlock09_valid k
  · exact rawBlock10_valid k
  · exact rawBlock11_valid k
  · exact rawBlock12_valid k
  · exact rawBlock13_valid k
  · exact rawBlock14_valid k
  · exact rawBlock15_valid k
  · exact rawBlock16_valid k
  · exact rawBlock17_valid k
  · exact rawBlock18_valid k
  · exact rawBlock19_valid k
  · exact rawBlock20_valid k
  · exact rawBlock21_valid k
  · exact rawBlock22_valid k
  · exact rawBlock23_valid k
  · exact rawBlock24_valid k
  · exact rawBlock25_valid k
  · exact rawBlock26_valid k
  · exact rawBlock27_valid k
  · exact rawBlock28_valid k
  · exact rawBlock29_valid k
  · exact rawBlock30_valid k
  · exact rawBlock31_valid k
  · exact rawBlock32_valid k
  · exact rawBlock33_valid k
  · exact rawBlock34_valid k
  · exact rawBlock35_valid k
  · exact rawBlock36_valid k
  · exact rawBlock37_valid k
  · exact rawBlock38_valid k
  · exact rawBlock39_valid k
  · exact rawBlock40_valid k
  · exact rawBlock41_valid k
  · exact rawBlock42_valid k
  · exact rawBlock43_valid k
  · exact rawBlock44_valid k
  · exact rawBlock45_valid k

/-- The index is exactly the zero-based index in the source JSON catalog. -/
def patterns (k : Fin 1840) : FourAggregatePattern graph :=
  let b : Fin 46 := ⟨k.val / 40, by have hk := k.isLt; omega⟩
  let j : Fin 40 := ⟨k.val % 40, by omega⟩
  decodePattern (rawBlocks b j) (rawBlocks_valid b j)

end MathFleetFourAggregateVega


namespace VegaSparseHalfCertificate
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Linear region from the eight-facet inscribed polygon. -/
def PatternDisk8Region (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) : Prop :=
  PatternFeasible G P w ∧ Disk8.Facets (patternU G P w) (patternV G P w)

/-- Optional finer linear region from the thirty-two-facet polygon. -/
def PatternDisk32Region (G : SimpleGraph V) (P : FourAggregatePattern G)
    (w : V → ℝ) : Prop :=
  PatternFeasible G P w ∧ Disk32.Facets (patternU G P w) (patternV G P w)

theorem pattern_disk8_sparse
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FourAggregatePattern G) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (h : PatternDisk8Region G P w) :
    OrdinaryHalf G w := by
  apply pattern_pair_norm_sparse G P w hw h.1
  exact Disk8.norm_of_facets (patternU G P w) (patternV G P w)
    (patternU_nonneg G P w hw) (patternV_nonneg G P w hw h.1.1) h.2

theorem pattern_disk32_sparse
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FourAggregatePattern G) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (h : PatternDisk32Region G P w) :
    OrdinaryHalf G w := by
  apply pattern_pair_norm_sparse G P w hw h.1
  exact Disk32.norm_of_facets (patternU G P w) (patternV G P w)
    (patternU_nonneg G P w hw) (patternV_nonneg G P w hw h.1.1) h.2

end VegaSparseHalfCertificate

namespace MathFleetFourAggregateVega
open VegaSparseHalfCertificate

def HasClippedPatternRegion (w : V → ℝ) : Prop :=
  ∃ k : Fin 1840, PatternClippedRegion graph (patterns k) w

def HasDisk8PatternRegion (w : V → ℝ) : Prop :=
  ∃ k : Fin 1840, PatternDisk8Region graph (patterns k) w

def HasDisk32PatternRegion (w : V → ℝ) : Prop :=
  ∃ k : Fin 1840, PatternDisk32Region graph (patterns k) w

/-- Precisely the finite clipped-pair and eight-facet alternatives used in
the compact linear search. This predicate is sufficient, not assumed total. -/
def HasPatternRegion (w : V → ℝ) : Prop :=
  HasClippedPatternRegion w ∨ HasDisk8PatternRegion w

theorem clipped_pattern_region_sparse (w : V → ℝ) (hw : ∀ u, 0 ≤ w u)
    (h : HasClippedPatternRegion w) : OrdinaryHalf graph w := by
  obtain ⟨k, hk⟩ := h
  exact pattern_clipped_sparse graph (patterns k) w hw hk

theorem disk8_pattern_region_sparse (w : V → ℝ) (hw : ∀ u, 0 ≤ w u)
    (h : HasDisk8PatternRegion w) : OrdinaryHalf graph w := by
  obtain ⟨k, hk⟩ := h
  exact pattern_disk8_sparse graph (patterns k) w hw hk

theorem disk32_pattern_region_sparse (w : V → ℝ) (hw : ∀ u, 0 ≤ w u)
    (h : HasDisk32PatternRegion w) : OrdinaryHalf graph w := by
  obtain ⟨k, hk⟩ := h
  exact pattern_disk32_sparse graph (patterns k) w hw hk

/-- Conditional finite-catalog witness theorem. A separate finite-cover proof
must establish the region disjunction before this theorem closes a target. -/
theorem pattern_region_sparse (w : V → ℝ) (hw : ∀ u, 0 ≤ w u)
    (h : HasPatternRegion w) : OrdinaryHalf graph w := by
  rcases h with hc | hd
  · exact clipped_pattern_region_sparse w hw hc
  · exact disk8_pattern_region_sparse w hw hd

theorem no_pattern_region_clipped (w : V → ℝ) (h : ¬ HasPatternRegion w)
    (k : Fin 1840) : ¬ PatternClippedRegion graph (patterns k) w := by
  intro hk
  exact h (Or.inl ⟨k, hk⟩)

theorem no_pattern_region_disk8 (w : V → ℝ) (h : ¬ HasPatternRegion w)
    (k : Fin 1840) : ¬ PatternDisk8Region graph (patterns k) w := by
  intro hk
  exact h (Or.inr ⟨k, hk⟩)

end MathFleetFourAggregateVega


