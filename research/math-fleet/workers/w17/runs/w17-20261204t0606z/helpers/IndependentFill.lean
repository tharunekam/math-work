import Mathlib

/-!
Reusable proportional filling of an independent base by a disjoint independent
filler. The finite-support and symmetric-cross calculation is adapted from the
local `hmix` proof inside the canonical
`continuous_razborov_two_fifths` theorem in
`Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.lean`.

These lemmas construct fractional halves. They do not prove that any particular
finite family supplies a suitable pair of independent sets for every weight.
-/

namespace MathFleetIndependentFill
noncomputable section
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]

def mass (w : W → ℝ) (I : Finset W) : ℝ := ∑ z ∈ I, w z

def energy (R : W → W → Prop) [DecidableRel R] (s : W → ℝ) : ℝ :=
  ∑ x : W, ∑ y : W, if R x y then s x * s y else 0

def cross (R : W → W → Prop) [DecidableRel R]
    (w : W → ℝ) (I J : Finset W) : ℝ :=
  ∑ v ∈ J, w v * (∑ x ∈ I, if R v x then w x else 0)

def mix (w : W → ℝ) (I J : Finset W) (c : ℝ) : W → ℝ :=
  fun z => if z ∈ I then w z else if z ∈ J then c * w z else 0

theorem independent_mixture_energy
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (w : W → ℝ) (I J : Finset W)
    (hIJ : Disjoint I J)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ R x y)
    (c : ℝ) :
    energy R (mix w I J c) = 2 * c * cross R w I J := by
  classical
  let s : W → ℝ := mix w I J c
  change (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) =
    2 * c * cross R w I J
  have hsupp_xy : (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) =
      ∑ x ∈ I ∪ J, ∑ y ∈ I ∪ J, if R x y then s x * s y else 0 := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
    · intro x hx
      have hx' : x ∉ I ∧ x ∉ J := by
        simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [s, mix, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
    · intro x _
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp only [Finset.mem_union, not_or] at hy
      simp only [s, mix, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
  rw [hsupp_xy, Finset.sum_union hIJ]
  simp_rw [Finset.sum_union hIJ]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hII : (∑ x ∈ I, ∑ y ∈ I, if R x y then s x * s y else 0) = 0 :=
    Finset.sum_eq_zero fun x hx =>
      Finset.sum_eq_zero fun y hy => if_neg (hI x hx y hy)
  have hJJ : (∑ x ∈ J, ∑ y ∈ J, if R x y then s x * s y else 0) = 0 :=
    Finset.sum_eq_zero fun x hx =>
      Finset.sum_eq_zero fun y hy => if_neg (hJ x hx y hy)
  have hJI : (∑ v ∈ J, ∑ x ∈ I, if R v x then s v * s x else 0) =
      c * cross R w I J := by
    dsimp only [cross]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvI : v ∉ I := Finset.disjoint_right.mp hIJ hv
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [s, mix, if_neg hvI, if_pos hv, if_pos hx]
    split_ifs <;> ring
  have hIJ_term : (∑ x ∈ I, ∑ v ∈ J, if R x v then s x * s v else 0) =
      c * cross R w I J := by
    rw [Finset.sum_comm, ← hJI]
    refine Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun x _ => ?_
    by_cases h : R x v
    · rw [if_pos h, if_pos (hSymm x v h), mul_comm]
    · rw [if_neg h, if_neg (fun h' => h (hSymm v x h'))]
  rw [hII, hIJ_term, hJI, hJJ]
  ring

theorem independent_proportional_half
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z)
    (I J : Finset W)
    (hIJ : Disjoint I J)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ R x y)
    (hIhalf : mass w I ≤ 1 / 2)
    (hJpos : 0 < mass w J)
    (hcap : 1 / 2 - mass w I ≤ mass w J) :
    ∃ s : W → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z : W, s z) = 1 / 2 ∧
      energy R s = 2 * (1 / 2 - mass w I) * cross R w I J / mass w J := by
  classical
  let r : ℝ := 1 / 2 - mass w I
  let c : ℝ := r / mass w J
  have hr : 0 ≤ r := sub_nonneg.mpr hIhalf
  have hc0 : 0 ≤ c := div_nonneg hr (le_of_lt hJpos)
  have hc1 : c ≤ 1 := (div_le_one hJpos).mpr hcap
  have hc_mul : c * mass w J = r := by
    dsimp only [c]
    field_simp [ne_of_gt hJpos]
  have hmass : mass w I + c * mass w J = 1 / 2 := by
    rw [hc_mul]
    dsimp only [r]
    ring
  let s : W → ℝ := mix w I J c
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s, mix]
    split_ifs
    · exact ⟨hw z, le_refl _⟩
    · exact ⟨mul_nonneg hc0 (hw z), by nlinarith [hw z]⟩
    · exact ⟨le_refl 0, hw z⟩
  · have hs_supp : ∑ z : W, s z = ∑ z ∈ I ∪ J, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_union, not_or] at hz
      simp only [s, mix, if_neg hz.1, if_neg hz.2]
    rw [hs_supp, Finset.sum_union hIJ]
    have hSI : ∑ z ∈ I, s z = mass w I :=
      Finset.sum_congr rfl fun z hz => by simp only [s, mix, if_pos hz]
    have hSJ : ∑ z ∈ J, s z = c * mass w J := by
      dsimp only [mass]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzI : z ∉ I := Finset.disjoint_right.mp hIJ hz
      simp only [s, mix, if_neg hzI, if_pos hz]
    rw [hSI, hSJ, hmass]
  · change energy R (mix w I J c) =
      2 * r * cross R w I J / mass w J
    rw [independent_mixture_energy R hSymm w I J hIJ hI hJ c]
    dsimp only [c]
    ring

theorem independent_proportional_sparse_half
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z)
    (I J : Finset W)
    (hIJ : Disjoint I J)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ R x y)
    (hIhalf : mass w I ≤ 1 / 2)
    (hJpos : 0 < mass w J)
    (hcap : 1 / 2 - mass w I ≤ mass w J)
    (hcost : 50 * (1 / 2 - mass w I) * cross R w I J ≤ mass w J) :
    ∃ s : W → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z : W, s z) = 1 / 2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨s, hs, hmass, henergy⟩ :=
    independent_proportional_half R hSymm w hw I J hIJ hI hJ hIhalf hJpos hcap
  refine ⟨s, hs, hmass, ?_⟩
  rw [henergy]
  calc
    25 * (2 * (1 / 2 - mass w I) * cross R w I J / mass w J) =
        (50 * (1 / 2 - mass w I) * cross R w I J) / mass w J := by ring
    _ ≤ 1 := (div_le_one hJpos).mpr hcost

end
end MathFleetIndependentFill
