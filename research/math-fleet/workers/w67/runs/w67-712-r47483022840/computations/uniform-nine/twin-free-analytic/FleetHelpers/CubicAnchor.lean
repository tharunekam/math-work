import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace FleetHelpers.CubicAnchor

/-- In a cubic expansion with vanishing linear term and nonpositive quadratic
term, extrapolation can only improve a value already above its anchor. -/
theorem extrapolate (c a b t : ℝ) (ha : 0 ≤ a)
    (hgain : c < c + (b - a)) (ht : 1 ≤ t) :
    c + (b - a) ≤ c + t ^ 2 * (b * t - a) := by
  have hab : 0 < b - a := by linarith
  have hb : 0 ≤ b := by linarith
  have hbt : b - a ≤ b * t - a := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ht)]
  have ht2 : 1 ≤ t ^ 2 := by
    nlinarith [sq_nonneg (t - 1)]
  have hprod := mul_nonneg (sub_nonneg.mpr ht2) (le_trans hab.le hbt)
  nlinarith only [hprod, hbt]

/-- Move from an anchor `b` through a point `x` in a simplex face until
one positive coordinate first vanishes. Coordinates already equal to zero
stay zero. The decreasing coordinate hypothesis excludes the trivial ray. -/
theorem ray_exit {I : Type*} [Fintype I] (b x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, 0 < b i → 0 < x i) (hdec : ∃ i, x i < b i) :
    ∃ t : ℝ, 1 < t ∧ (∀ i, 0 ≤ b i + t * (x i - b i)) ∧
      (∀ i, x i = 0 → b i + t * (x i - b i) = 0) ∧
      ∃ i, 0 < x i ∧ b i + t * (x i - b i) = 0 := by
  classical
  let A := Finset.univ.filter fun i => x i < b i
  let q := fun i => b i / (b i - x i)
  let Q := A.image q
  obtain ⟨j, hj⟩ := hdec
  have hA : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hQ : Q.Nonempty := hA.image q
  let t := Q.min' hQ
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (Q.min'_mem hQ)
  have hkx : x k < b k := (Finset.mem_filter.mp hk).2
  have hd : 0 < b k - x k := sub_pos.mpr hkx
  have hxp : 0 < x k := hs k (lt_of_le_of_lt (hx k) hkx)
  have hte : t = b k / (b k - x k) := he.symm
  have ht : 1 < t := by
    rw [hte]
    apply (lt_div_iff₀ hd).2
    linarith
  refine ⟨t, ht, ?_, ?_, k, hxp, ?_⟩
  · intro i
    by_cases hi : x i < b i
    · have hai : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hiq : q i ∈ Q := Finset.mem_image.mpr ⟨i, hai, rfl⟩
      have hbound : t ≤ b i / (b i - x i) := Q.min'_le _ hiq
      have := (le_div_iff₀ (sub_pos.mpr hi)).mp hbound
      nlinarith
    · exact add_nonneg (hb i) (mul_nonneg (by linarith) (sub_nonneg.mpr (le_of_not_gt hi)))
  · intro i hi
    have hbi : b i = 0 := by
      by_contra h
      have hip := hs i (lt_of_le_of_ne (hb i) (Ne.symm h))
      linarith
    simp [hi, hbi]
  · have heq := (eq_div_iff (ne_of_gt hd)).mp hte
    nlinarith

end FleetHelpers.CubicAnchor
