import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact strip and progression enclosures used in complete_directions_v3.py. -/
namespace JSP550Strip

/-- Integer filters in the search follow from the real approximation and
an isolating interval with consecutive integer numerators. -/
theorem strip_error {α : ℝ} {L S C p q : ℤ}
    (hs : 0 < S) (hq : 0 < q)
    (hlo : (L:ℝ)/(S:ℝ) < α) (hhi : α < ((L:ℝ)+1)/(S:ℝ))
    (hpos : 0 < α - (p:ℝ)/(q:ℝ))
    (herr : α - (p:ℝ)/(q:ℝ) < (C:ℝ)/(q:ℝ)^2) :
    (L*q-S*p)*q < S*C ∧ -q < L*q-S*p := by
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hu := (div_lt_div_iff₀ hq' hs').mp ((sub_pos.mp hpos).trans hhi)
  have hl : (L:ℝ)/(S:ℝ) < (p:ℝ)/(q:ℝ) + (C:ℝ)/(q:ℝ)^2 := by linarith
  field_simp [hq', hs'] at hl
  constructor
  · exact_mod_cast (show ((L:ℝ)*q-S*p)*q < S*C by nlinarith [hl])
  · exact_mod_cast (show -(q:ℝ) < L*q-S*p by linarith [hu])

def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)

private theorem ceilDiv_le_iff {a b c : ℤ} (hb : 0 < b) :
    ceilDiv a b ≤ c ↔ a ≤ c*b := by
  rw [ceilDiv, neg_le, Int.le_ediv_iff_mul_le hb, neg_mul]
  omega

/-- Both inclusive bounds on t and the sign-independent narrowed bounds on
theta*q use precisely the outward rounding of the rectangular enclosure. -/
theorem determinant_enclosure {L S C Q E p q p₀ q₀ : ℤ}
    (hs : 0 < S) (hc : 0 < C) (hQ : 0 < Q) (hqlo : Q ≤ q) (hqhi : q ≤ E)
    (hq₀ : 0 < q₀)
    (herr : (L*q-S*p)*q < S*C) (hneg : -q < L*q-S*p) :
    let θ := L*q₀-S*p₀
    let t := q₀*p-p₀*q
    let margin := ceilDiv (q₀*S*C) Q
    ceilDiv (min (θ*Q) (θ*E) - margin) S ≤ t ∧
      t ≤ (max (θ*Q) (θ*E) + q₀*E)/S ∧
      S*t-q₀*E ≤ θ*q ∧ θ*q ≤ S*t+margin := by
  dsimp only
  set θ := L*q₀-S*p₀
  set t := q₀*p-p₀*q
  set err := L*q-S*p
  set margin := ceilDiv (q₀*S*C) Q
  have hid : S*t = θ*q - q₀*err := by dsimp [t, θ, err]; ring
  have hmargin : q₀*S*C ≤ margin*Q := (ceilDiv_le_iff hQ).mp (le_refl _)
  have hsmall : err*Q < S*C := by
    by_cases hsign : 0 ≤ err
    · exact (mul_le_mul_of_nonneg_left hqlo hsign).trans_lt herr
    · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) hQ.le).trans_lt (mul_pos hs hc)
  have he : q₀*err ≤ margin := by
    apply le_of_lt
    apply (mul_lt_mul_iff_left₀ hQ).mp
    calc
      q₀*err*Q = q₀*(err*Q) := mul_assoc _ _ _
      _ < q₀*(S*C) := mul_lt_mul_of_pos_left hsmall hq₀
      _ = q₀*S*C := (mul_assoc _ _ _).symm
      _ ≤ margin*Q := hmargin
  have he' : -(q₀*E) ≤ q₀*err := by
    have hh : -E ≤ err := by omega
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left hh hq₀.le
  have hθ : min (θ*Q) (θ*E) ≤ θ*q ∧ θ*q ≤ max (θ*Q) (θ*E) := by
    by_cases hsign : 0 ≤ θ
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hqlo hsign),
        (mul_le_mul_of_nonneg_left hqhi hsign).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hqhi (by omega)),
        (mul_le_mul_of_nonpos_left hqlo (by omega)).trans (le_max_left _ _)⟩
  rw [ceilDiv_le_iff hs, Int.le_ediv_iff_mul_le hs, mul_comm t S]
  omega

/-- Positive and negative slopes use floors and ceilings with positive
denominators after any necessary change of signs. -/
theorem slice_bounds {θ q l u : ℤ} (hl : l ≤ θ*q) (hu : θ*q ≤ u) :
    (0 < θ → ceilDiv l θ ≤ q ∧ q ≤ u/θ) ∧
    (θ < 0 → ceilDiv (-u) (-θ) ≤ q ∧ q ≤ (-l)/(-θ)) ∧
    (θ = 0 → l ≤ 0 ∧ 0 ≤ u) := by
  refine ⟨fun h => ?_, (fun h => ?_), (fun h => ?_)⟩
  · rw [ceilDiv_le_iff h, Int.le_ediv_iff_mul_le h, mul_comm q θ]
    exact ⟨hl, hu⟩
  · have h' := neg_pos.mpr h
    rw [ceilDiv_le_iff h', Int.le_ediv_iff_mul_le h', mul_neg, mul_comm q θ]
    omega
  · subst θ; simp_all

/-- The inverse congruence reconstructs every candidate denominator, including
modulus one, for which the congruence is automatic. -/
theorem denominator_residue {q₀ p₀ inv t p q : ℤ}
    (hi : p₀*inv ≡ 1 [ZMOD q₀]) (ht : t = q₀*p-p₀*q) :
    q ≡ -t*inv [ZMOD q₀] := by
  have hd : p₀*q ≡ -t [ZMOD q₀] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-p, ?_⟩
    rw [ht]; ring
  have h₁ := hi.mul_right q
  have h₂ := hd.mul_right inv
  calc
    q ≡ (p₀*inv)*q [ZMOD q₀] := by simpa using h₁.symm
    _ = (p₀*q)*inv := by ring
    _ ≡ -t*inv [ZMOD q₀] := h₂

/-- The range starting at low+(residue-low)%q₀ and stepping by q₀
contains every matching integer at or above low. -/
theorem on_progression {q₀ residue q low : ℤ} (hq₀ : 0 < q₀)
    (hlo : low ≤ q) (hmod : q ≡ residue [ZMOD q₀]) :
    ∃ j : ℕ, q = low + (residue-low)%q₀ + (j:ℤ)*q₀ := by
  have hdiv : 0 ≤ (q-low)/q₀ := Int.ediv_nonneg (sub_nonneg.mpr hlo) hq₀.le
  refine ⟨((q-low)/q₀).toNat, ?_⟩
  rw [Int.toNat_of_nonneg hdiv]
  have hr : (q-low)%q₀ = (residue-low)%q₀ := hmod.sub_right low
  have h := Int.ediv_mul_add_emod (q-low) q₀
  omega

#print axioms strip_error
#print axioms determinant_enclosure
#print axioms slice_bounds
#print axioms denominator_residue
#print axioms on_progression

end JSP550Strip
