import W34OccupiedArc
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.ModEq

/-! # Counting lifted integer points using a primitive lattice direction -/

namespace W34LatticeStrip

def det (q b t₀ z₀ : ℤ) (z : ℤ → ℤ) (t : ℤ) : ℤ :=
  q*(z t-z₀)-b*(t-t₀)

theorem same_det_residue {q b t₀ z₀ t s : ℤ} (z : ℤ → ℤ) (hc : IsCoprime q b)
    (he : det q b t₀ z₀ z t = det q b t₀ z₀ z s) : q ∣ s-t := by
  apply hc.dvd_of_dvd_mul_left
  refine ⟨z s-z t,?_⟩
  unfold det at he
  linarith only [he]

theorem coordinates_injective {q b : ℤ} (hc : IsCoprime q b)
    (t₀ z₀ : ℤ) (z : ℤ → ℤ) :
    Function.Injective (fun t : ℤ => (det q b t₀ z₀ z t,(t-t₀)/q)) := by
  intro t s h
  have hd := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  change (t-t₀)/q=(s-t₀)/q at he
  have hdiv := same_det_residue z hc hd
  have hd' : q ∣ (s-t₀)-(t-t₀) := by
    rw [show (s-t₀)-(t-t₀)=s-t by ring]
    exact hdiv
  have hr := Int.modEq_iff_dvd.mpr hd'
  change (t-t₀)%q=(s-t₀)%q at hr
  have ha := Int.emod_add_ediv_mul (t-t₀) q
  have hb := Int.emod_add_ediv_mul (s-t₀) q
  rw [hr,he] at ha
  omega

theorem rectangle_count (T : Finset ℤ) {q b t₀ z₀ g K : ℤ} (z : ℤ → ℤ)
    (hc : IsCoprime q b) (hq : 0 < q) (hg : 0 ≤ g) (hK : 0 ≤ K)
    (ht : ∀ t ∈ T, t₀ ≤ t ∧ t ≤ t₀+q*g)
    (hd : ∀ t ∈ T, |det q b t₀ z₀ z t| ≤ K) :
    (T.card:ℤ) ≤ (2*K+1)*(g+1) := by
  let f := fun t : ℤ => (det q b t₀ z₀ z t,(t-t₀)/q)
  have hs : T.image f ⊆ (Finset.Icc (-K) K) ×ˢ (Finset.Icc 0 g) := by
    intro p h
    obtain ⟨t,hT,rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr (abs_le.mp (hd t hT)),Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
    · exact Int.ediv_nonneg (sub_nonneg.mpr (ht t hT).1) hq.le
    · have hdiv := Int.ediv_le_ediv hq (show t-t₀ ≤ q*g by linarith only [(ht t hT).2])
      simpa only [Int.mul_ediv_cancel_left _ (ne_of_gt hq)] using hdiv
  have hn := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (coordinates_injective hc t₀ z₀ z),Finset.card_product] at hn
  have hz : (T.card:ℤ) ≤ ((Finset.Icc (-K) K).card:ℤ)*((Finset.Icc 0 g).card:ℤ) := by
    exact_mod_cast hn
  rw [Int.card_Icc_of_le (a := -K) (b := K) (by omega),
    Int.card_Icc_of_le (a := 0) (b := g) (by omega)] at hz
  convert hz using 1 <;> ring

theorem interpolation_bound {s Q u v w d : ℝ} (hs : 0 ≤ s) (hQ : s ≤ Q)
    (hu : |u| ≤ d) (hv : |v| ≤ d) (hw : |w| ≤ d) :
    |(Q-s)*u+s*v-Q*w| ≤ 2*Q*d := by
  have hs' := sub_nonneg.mpr hQ
  have hQ' := hs.trans hQ
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hs'
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hs'
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hs
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hs
  have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hQ'
  have h₆ := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hQ'
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,h₆],by linarith only [h₂,h₄,h₅]⟩

theorem determinant_bound {t t₀ z₀ q b g : ℤ} (z : ℤ → ℤ) {θ β d : ℝ}
    (hg : 0 < g) (ht : t₀ ≤ t ∧ t ≤ t₀+q*g)
    (hlo : |(t₀:ℝ)*θ-β-z₀| ≤ d)
    (hhi : |((t₀:ℝ)+q*g)*θ-β-((z₀:ℝ)+b*g)| ≤ d)
    (hmid : |(t:ℝ)*θ-β-z t| ≤ d) :
    |(det q b t₀ z₀ z t:ℝ)| ≤ 2*(q:ℝ)*d := by
  have hx : (0:ℝ) ≤ (t:ℝ)-t₀ := by exact_mod_cast sub_nonneg.mpr ht.1
  have hx' : (t:ℝ)-t₀ ≤ (q:ℝ)*g := by exact_mod_cast (show t-t₀ ≤ q*g by linarith only [ht.2])
  have h := interpolation_bound hx hx' hlo hhi hmid
  have he :
      ((q:ℝ)*g-((t:ℝ)-t₀))*((t₀:ℝ)*θ-β-z₀) +
      ((t:ℝ)-t₀)*(((t₀:ℝ)+q*g)*θ-β-((z₀:ℝ)+b*g)) -
      ((q:ℝ)*g)*((t:ℝ)*θ-β-z t) = (g:ℝ)*(det q b t₀ z₀ z t:ℝ) := by
    unfold det
    push_cast
    ring
  rw [he,abs_mul,abs_of_pos (show (0:ℝ) < (g:ℝ) by exact_mod_cast hg)] at h
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (g:ℝ) by exact_mod_cast hg)).mp
  nlinarith only [h]

end W34LatticeStrip
