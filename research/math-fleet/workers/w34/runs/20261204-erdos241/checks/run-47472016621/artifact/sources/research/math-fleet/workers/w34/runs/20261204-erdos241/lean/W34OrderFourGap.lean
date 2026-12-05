import W34OrderFourCounts

/-! # An order-four character excludes full signed support at odd cardinality -/

open scoped ComplexConjugate

namespace W34OrderFourGap

open W34GroupSigned W34GroupFourier W34SignedTransform
open W34OrderFourArithmetic W34OrderFourCounts

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem perfect_nonprincipal_cubic {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    amplitude A ψ*amplitude A ψ*conj (amplitude A ψ) +
      amplitude A (ψ+ψ)*conj (amplitude A ψ) -
      (2*(A.card:ℂ)-2)*amplitude A ψ=0 := by
  have hzero : amplitude (Finset.univ : Finset G) ψ=0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  have h := signed_spectral_identity hB3 ψ
  rw [hS,hzero] at h
  linear_combination h

theorem signedSupport_ne_univ_of_order_four {A : Finset G} (hB3 : IsB3 A)
    (hodd : Odd A.card) {χ : AddChar G ℂ} (h2 : χ+χ ≠ 0)
    (h4 : (χ+χ)+(χ+χ)=0) : signedSupport A ≠ Finset.univ := by
  intro hS
  obtain ⟨u,v,k,hF,hK,hp,hp'⟩ := amplitude_coordinates A χ h4
  have hpar : (A.card:ℤ)%2=1 := by
    obtain ⟨b,hb⟩ := hodd
    omega
  have hk : k ≠ 0 := by omega
  have huv : u ≠ 0 ∨ v ≠ 0 := by omega
  have hχ : χ ≠ 0 := by
    intro h
    apply h2
    rw [h,zero_add]
  have hd := perfect_nonprincipal_cubic hB3 hS h2
  rw [h4,amplitude_zero,hK] at hd
  have hdr := congrArg Complex.re hd
  norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re] at hdr
  have hdz : (k^2-((A.card:ℤ)-2))*k=0 := by
    have e : ((k:ℝ)^2-((A.card:ℝ)-2))*(k:ℝ)=0 := by nlinarith only [hdr]
    exact_mod_cast e
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp hdz).resolve_right hk)
  have hs := perfect_nonprincipal_cubic hB3 hS hχ
  rw [hF,hK] at hs
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im] at hr hi
  apply no_gaussian_coordinates hk huv hm
  · have e : ((u:ℝ)^2+(v:ℝ)^2-(2*(A.card:ℝ)-2)+(k:ℝ))*(u:ℝ)=0 := by
      nlinarith only [hr]
    exact_mod_cast e
  · have e : ((u:ℝ)^2+(v:ℝ)^2-(2*(A.card:ℝ)-2)-(k:ℝ))*(v:ℝ)=0 := by
      nlinarith only [hi]
    exact_mod_cast e

theorem exists_hole_of_order_four {A : Finset G} (hB3 : IsB3 A)
    (hodd : Odd A.card) {χ : AddChar G ℂ} (h2 : χ+χ ≠ 0)
    (h4 : (χ+χ)+(χ+χ)=0) : ∃ x : G, x ∉ signedSupport A := by
  classical
  by_contra! hall
  exact signedSupport_ne_univ_of_order_four hB3 hodd h2 h4 (Finset.eq_univ_of_forall hall)

end W34OrderFourGap
