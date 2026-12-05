import FleetHelpers.NormalizedDeficit
import Mathlib.Data.Nat.Choose.Basic

namespace FleetHelpers.DeficitLimit

/-- The constant selected by the large-clique normalized-deficit limit. -/
noncomputable def normalizedConstant (r : ℕ) (d : ℕ → ℝ) : ℝ :=
  sInf ((normalizedDeficit r d) '' Set.Ici (max 2 r))

/-- De Caen's lower bound on the missing proportion, after scaling by the
number of colors, dominates the fixed factorial at every admissible order. -/
theorem factorial_le_normalizedDeficit {r k : ℕ} (d : ℕ → ℝ) (hrk : r ≤ k)
    (bound : d k ≤ 1-1/((k-1).choose (r-1) : ℝ)) :
    ((r-1).factorial : ℝ) ≤ normalizedDeficit r d k := by
  let q := k-1
  let a := r-1
  have haq : a ≤ q := Nat.sub_le_sub_right hrk 1
  have cp : (0 : ℝ) < (q.choose a : ℝ) := by exact_mod_cast Nat.choose_pos haq
  have coeff : (a.factorial : ℝ)*(q.choose a : ℝ) ≤ (q : ℝ)^a := by
    have h : a.factorial*q.choose a ≤ q^a := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast h
  have base : 1/(q.choose a : ℝ) ≤ 1-d k := by
    change d k ≤ 1-1/(q.choose a : ℝ) at bound
    linarith
  change (a.factorial : ℝ) ≤ (q : ℝ)^a*(1-d k)
  calc
    _ ≤ (q : ℝ)^a/(q.choose a : ℝ) := (le_div_iff₀ cp).mpr coeff
    _ = (q : ℝ)^a*(1/(q.choose a : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left base (by positivity)

/-- For r≥2 the infimum lies between (r-1)! and (r-1)^(r-1). The lower
bound uses de Caen at the nontrivial orders. The upper endpoint already
comes from forbidden order r, where the edge density is zero. -/
theorem normalizedConstant_mem (r : ℕ) (hr : 2 ≤ r) (d : ℕ → ℝ) (diagonal : d r = 0)
    (decaen : ∀ k, r < k → d k ≤ 1-1/((k-1).choose (r-1) : ℝ)) :
    normalizedConstant r d ∈ Set.Icc ((r-1).factorial : ℝ) (((r-1 : ℕ) : ℝ)^(r-1)) := by
  let S := (normalizedDeficit r d) '' Set.Ici (max 2 r)
  have point : normalizedDeficit r d r ∈ S := ⟨r,max_le hr le_rfl,rfl⟩
  have lower : ∀ x ∈ S, ((r-1).factorial : ℝ) ≤ x := by
    rintro x ⟨k,hk,rfl⟩
    have hrk : r ≤ k := (le_max_right 2 r).trans hk
    apply factorial_le_normalizedDeficit d hrk
    rcases hrk.eq_or_lt with rfl | strict
    · simp [diagonal]
    · exact decaen k strict
  refine ⟨le_csInf ⟨_,point⟩ lower,?_⟩
  change sInf S ≤ ((r-1 : ℕ) : ℝ)^(r-1)
  have at_r := csInf_le (show BddBelow S from ⟨_,lower⟩) point
  simpa only [normalizedDeficit,diagonal,sub_zero,mul_one] using at_r

end FleetHelpers.DeficitLimit
