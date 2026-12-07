import Mathlib

namespace Erdos132.IntegralCoordinateProfile

open Finset

/-- A rational-algebraic real number has a nonzero integer multiple
integral over the integers. This uses localization, not rounding. -/
theorem integer_multiple (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ ((m : ℝ) * x) := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (R := ℤ) (Rₘ := ℚ) (S := ℝ) (nonZeroDivisors ℤ) x hx.isIntegral
  refine ⟨m.val, mem_nonZeroDivisors_iff_ne_zero.mp m.property, ?_⟩
  simpa [Submonoid.smul_def, Algebra.smul_def] using hm

/-- One nonzero integer works for all coordinates, including the empty tuple. -/
theorem common_integer_multiple {I : Type*} [Fintype I]
    (x : I → ℝ) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ i, IsIntegral ℤ ((c : ℝ) * x i) := by
  classical
  choose m hn hm using fun i => integer_multiple (x i) (hx i)
  let c : ℤ := ∏ i : I, m i
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  refine ⟨c, hc, ?_⟩
  intro i
  have hd : m i ∣ c := dvd_prod_of_mem m (mem_univ i)
  obtain ⟨k, hk⟩ := hd
  have ik : IsIntegral ℤ (k : ℝ) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := k))
  have eq : (c : ℝ) * x i = (k : ℝ) * ((m i : ℝ) * x i) := by
    rw [hk, Int.cast_mul]
    ring
  rw [eq]
  exact ik.mul (hm i)

noncomputable def sq {V : Type*} (P : V → Fin 2 → ℝ) (i j : V) : ℝ :=
  (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2

theorem scale_sq {V : Type*} (P : V → Fin 2 → ℝ) (c : ℝ) (i j : V) :
    sq (fun i k => c * P i k) i j = c^2 * sq P i j := by
  unfold sq
  ring

/-- Positive scaling reflects and preserves strict real order. -/
theorem positive_scale_lt_iff {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    s * a < s * b ↔ a < b := by
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn hs.le)) h
  · intro h
    exact mul_lt_mul_of_pos_left h hs

/-- Real-algebraic placements may be replaced by algebraic-integer
placements without changing any equality, strict order, or zero label.
No degree bound or total-reality assumption is introduced. -/
theorem integral_profile {V : Type*} [Fintype V]
    (P : V → Fin 2 → ℝ) (hP : ∀ i k, IsAlgebraic ℚ (P i k)) :
    ∃ Q : V → Fin 2 → ℝ, (∀ i k, IsIntegral ℤ (Q i k)) ∧
      (∀ i j k l, (sq Q i j < sq Q k l ↔ sq P i j < sq P k l) ∧
        (sq Q i j = sq Q k l ↔ sq P i j = sq P k l)) ∧
      (∀ i j, sq Q i j = 0 ↔ sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Q) := by
  classical
  obtain ⟨c,hc,hi⟩ := common_integer_multiple
    (fun u : V × Fin 2 => P u.1 u.2) (fun u => hP u.1 u.2)
  have hn : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hp : 0 < (c : ℝ)^2 := sq_pos_of_ne_zero hn
  let Q : V → Fin 2 → ℝ := fun i k => (c : ℝ) * P i k
  have hs (i j : V) : sq Q i j = (c : ℝ)^2 * sq P i j :=
    scale_sq P (c : ℝ) i j
  refine ⟨Q,fun i k => hi (i,k),?_,?_,?_⟩
  · intro i j k l
    rw [hs,hs]
    exact ⟨positive_scale_lt_iff hp _ _, ⟨fun h => mul_left_cancel₀ (ne_of_gt hp) h,
      fun h => congrArg (fun t : ℝ => (c : ℝ)^2 * t) h⟩⟩
  · intro i j
    rw [hs, mul_eq_zero]
    simp [ne_of_gt hp]
  · intro h i j hij
    apply h
    funext k
    exact mul_left_cancel₀ hn (congrFun hij k)

/-- Every squared distance of an algebraic-integer placement is itself integral. -/
theorem integral_sq {V : Type*} (Q : V → Fin 2 → ℝ)
    (hQ : ∀ i k, IsIntegral ℤ (Q i k)) (i j : V) :
    IsIntegral ℤ (sq Q i j) :=
  ((hQ i 0).sub (hQ j 0)).pow 2 |>.add (((hQ i 1).sub (hQ j 1)).pow 2)

end Erdos132.IntegralCoordinateProfile

#print axioms Erdos132.IntegralCoordinateProfile.integer_multiple
#print axioms Erdos132.IntegralCoordinateProfile.common_integer_multiple
#print axioms Erdos132.IntegralCoordinateProfile.scale_sq
#print axioms Erdos132.IntegralCoordinateProfile.positive_scale_lt_iff
#print axioms Erdos132.IntegralCoordinateProfile.integral_profile
#print axioms Erdos132.IntegralCoordinateProfile.integral_sq
