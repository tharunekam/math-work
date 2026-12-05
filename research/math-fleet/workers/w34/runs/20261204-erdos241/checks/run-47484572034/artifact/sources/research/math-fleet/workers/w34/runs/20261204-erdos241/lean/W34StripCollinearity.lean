import W34LatticeStrip

/-! # Dense lifted integer points lie on their primitive endpoint line -/

namespace W34StripCollinearity

open W34LatticeStrip

theorem collinear_of_many {T : Finset ℤ} {q b t₀ z₀ g : ℤ} (z : ℤ → ℤ) {d : ℝ}
    (hc : IsCoprime q b) (hq : 0 < q) (hg : 0 < g) (hd : 0 ≤ d)
    (ht : ∀ t ∈ T, t₀ ≤ t ∧ t ≤ t₀+q*g)
    (hdet : ∀ t ∈ T, |(det q b t₀ z₀ z t:ℝ)| ≤ 2*(q:ℝ)*d)
    (hmany : 12*(q:ℝ)*g*d < (T.card:ℝ)) :
    ∀ t ∈ T, det q b t₀ z₀ z t = 0 := by
  intro t hT
  by_contra hne
  let K : ℤ := ⌊2*(q:ℝ)*d⌋
  have hqr : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hgr : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ g by omega)
  have hK : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  have hKr : (K:ℝ) ≤ 2*(q:ℝ)*d := Int.floor_le _
  have hKcap (x : ℤ) (hx : x ∈ T) : |det q b t₀ z₀ z x| ≤ K := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_abs] using hdet x hx
  have bound := rectangle_count T z hc hq hg.le hK ht hKcap
  have hb : (T.card:ℝ) ≤ (2*(K:ℝ)+1)*((g:ℝ)+1) := by exact_mod_cast bound
  have h1 : (1:ℤ) ≤ |det q b t₀ z₀ z t| := by
    have h := abs_pos.mpr hne
    omega
  have h1' : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast h1.trans (hKcap t hT)
  have hleft : 2*(K:ℝ)+1 ≤ 6*(q:ℝ)*d := by linarith only [hKr,h1']
  have hright : (g:ℝ)+1 ≤ 2*(g:ℝ) := by linarith only [hgr]
  have hprod := mul_le_mul hleft hright (show (0:ℝ) ≤ (g:ℝ)+1 by linarith) (by positivity)
  nlinarith only [hb,hprod,hmany]

theorem residue_on_line {T : Finset ℤ} {q b t₀ z₀ : ℤ} (z : ℤ → ℤ)
    (hc : IsCoprime q b) (hline : ∀ t ∈ T, det q b t₀ z₀ z t = 0)
    {s t : ℤ} (hs : s ∈ T) (ht : t ∈ T) : q ∣ t-s :=
  same_det_residue z hc ((hline s hs).trans (hline t ht).symm)

theorem line_card_le {T : Finset ℤ} {q b t₀ z₀ g : ℤ} (z : ℤ → ℤ)
    (hc : IsCoprime q b) (hq : 0 < q) (hg : 0 ≤ g)
    (ht : ∀ t ∈ T, t₀ ≤ t ∧ t ≤ t₀+q*g) (hl : ∀ t ∈ T, det q b t₀ z₀ z t = 0) :
    (T.card:ℤ) ≤ g+1 := by
  have h := rectangle_count T z hc hq hg (le_refl (0:ℤ)) ht
    (fun x hx => by rw [hl x hx,abs_zero])
  simpa only [mul_zero,zero_add,one_mul] using h

theorem endpoint_drift {θ β d : ℝ} {t₀ z₀ q b g : ℤ} (hg : 0 ≤ g)
    (hlo : |(t₀:ℝ)*θ-β-z₀| ≤ d)
    (hhi : |((t₀:ℝ)+q*g)*θ-β-((z₀:ℝ)+b*g)| ≤ d) :
    (g:ℝ)*|(q:ℝ)*θ-b| ≤ 2*d := by
  rw [← abs_of_nonneg (show (0:ℝ) ≤ (g:ℝ) by exact_mod_cast hg),← abs_mul]
  have he : (g:ℝ)*((q:ℝ)*θ-b) =
      (((t₀:ℝ)+q*g)*θ-β-((z₀:ℝ)+b*g))-((t₀:ℝ)*θ-β-z₀) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith only [hhi,hlo])

theorem dense_strip_inverse {T : Finset ℤ} {q b t₀ z₀ g : ℤ} (z : ℤ → ℤ) {θ β d : ℝ}
    (hc : IsCoprime q b) (hq : 0 < q) (hg : 0 < g) (hd : 0 ≤ d)
    (ht : ∀ t ∈ T, t₀ ≤ t ∧ t ≤ t₀+q*g)
    (hlo : |(t₀:ℝ)*θ-β-z₀| ≤ d)
    (hhi : |((t₀:ℝ)+q*g)*θ-β-((z₀:ℝ)+b*g)| ≤ d)
    (hmid : ∀ t ∈ T, |(t:ℝ)*θ-β-z t| ≤ d)
    (hmany : 12*(q:ℝ)*g*d < (T.card:ℝ)) :
    (∀ s ∈ T, ∀ t ∈ T, q ∣ t-s) ∧ (T.card:ℤ) ≤ g+1 ∧
      (g:ℝ)*|(q:ℝ)*θ-b| ≤ 2*d := by
  have hl := collinear_of_many z hc hq hg hd ht
    (fun t hT => determinant_bound z hg (ht t hT) hlo hhi (hmid t hT)) hmany
  exact ⟨fun _ hs _ ht' => residue_on_line z hc hl hs ht',
    line_card_le z hc hq hg.le ht hl,endpoint_drift hg.le hlo hhi⟩

end W34StripCollinearity
