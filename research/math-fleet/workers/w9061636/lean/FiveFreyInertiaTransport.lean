import FiveFreyGaloisMatch

namespace BealCM.FiveFibre

/-- Coordinate changes between a pointed Frey chart and its Galois conjugate.
The three cross-multiplications give the integral equations in both charts. -/
theorem transport_frey_chart {R : Type*} [CommRing R] (σ : R≃+*R)
    (r₀ lambda μ L M D z y : R) (hL : σ lambda*L=lambda) (hM : σ μ*M=μ) (hr : lambda*D=σ r₀-r₀) :
    σ r₀+σ lambda*(L*(z-D))=r₀+lambda*z ∧ σ μ*(M*y)=μ*y := by
  constructor
  · linear_combination (z-D)*hL-hr
  · linear_combination y*hM

/-- The ordinate multiplier on the special fibre is determined up to sign
by its square. This is proved upstairs, so no cancellation of the zero
residue of the chart denominator is involved. -/
theorem residue_ordinate_multiplier {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (red : R→+*k) (σ : R≃+*R) (inertia : ∀a,red (σ a)=red a)
    (r₀ rs lambda μ L M : R) (hλ : lambda≠0) (hsep : red (r₀-rs)≠0)
    (hL : σ lambda*L=lambda) (hM : σ μ*M=μ) (hμ : μ^2=lambda^5*(r₀-rs)) :
    (red M)^2=(red L)^5 := by
  have hσλ : σ lambda≠0 := by simpa using hλ
  have hσμ := congrArg σ hμ
  simp only [map_pow,map_mul,map_sub] at hσμ
  have h : (σ lambda)^5*(M^2*(σ r₀-σ rs))=(σ lambda)^5*(L^5*(r₀-rs)) := calc
    _ = (σ μ*M)^2 := by rw [mul_pow,hσμ]; ring
    _ = _ := by rw [hM,hμ,←hL,mul_pow]; ring
  have e := congrArg red (mul_left_cancel₀ (pow_ne_zero _ hσλ) h)
  simp only [map_mul,map_sub,map_pow,inertia] at e
  exact mul_right_cancel₀ (by simpa only [map_sub] using hsep) e

/-- For a lift of order five on the ordinate denominator the product of all
five Galois conjugates of the multiplier telescopes to one upstairs. It
follows that its residue has fifth power one. -/
theorem fifth_order_multiplier {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (red : R→+*k) (σ : R≃+*R) (inertia : ∀a,red (σ a)=red a)
    (μ M : R) (hμ : μ≠0) (hM : σ μ*M=μ) (ht : σ (σ (σ (σ (σ μ))))=μ) :
    (red M)^5=1 := by
  let P : ℕ→R := Nat.rec 1 (fun _ v=>σ v*M)
  let u : ℕ→R := Nat.rec μ (fun _ v=>σ v)
  have hu : ∀n,u n*P n=μ := by
    intro n
    induction n with
    | zero => simp [u,P]
    | succ n ih =>
      change σ (u n)*(σ (P n)*M)=μ
      rw [←mul_assoc,←map_mul,ih,hM]
  have hP : ∀n, red (P n)=(red M)^n := by
    intro n
    induction n with
    | zero => simp [P]
    | succ n ih =>
      change red (σ (P n)*M)=_
      rw [map_mul,inertia,ih,pow_succ]
  have hn := hu 5
  change σ (σ (σ (σ (σ μ))))*P 5=μ at hn
  rw [ht] at hn
  have he : P 5=1 := mul_left_cancel₀ hμ (by simpa using hn)
  rw [←hP,he,map_one]

/-- For a wild generator the integral cyclotomic scale is fixed. Since the
ordinate lift has odd order, the only residue multiplier is one. -/
theorem wild_ordinate_fixed {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (red : R→+*k) (σ : R≃+*R) (inertia : ∀a,red (σ a)=red a)
    (r₀ rs lambda μ M : R) (hλ : lambda≠0) (hμ₀ : μ≠0) (hsep : red (r₀-rs)≠0)
    (hfix : σ lambda=lambda) (hM : σ μ*M=μ) (hμ : μ^2=lambda^5*(r₀-rs))
    (ht : σ (σ (σ (σ (σ μ))))=μ) : red M=1 := by
  have h₂ := residue_ordinate_multiplier red σ inertia r₀ rs lambda μ 1 M hλ hsep (by simp [hfix]) hM hμ
  have h₅ := fifth_order_multiplier red σ inertia μ M hμ₀ hM ht
  simp only [map_one,one_pow] at h₂
  calc red M = ((red M)^2)^2*red M := by rw [h₂]; ring
       _ = (red M)^5 := by ring
       _ = 1 := h₅

/-- A tame inversion on the fifth root of unity acts by slope -1 on the
normalized abscissa and by a square root of -1 on the ordinate. -/
theorem tame_ordinate_square {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (red : R→+*k) (σ : R≃+*R) (inertia : ∀a,red (σ a)=red a)
    (r₀ rs z μ M : R) (hz : z≠1) (hz₀ : red z=1) (hsep : red (r₀-rs)≠0)
    (hinv : z*σ z=1) (hM : σ μ*M=μ) (hμ : μ^2=(z-1)^5*(r₀-rs)) : (red M)^2= -1 := by
  have hL : σ (z-1)*(-z)=z-1 := by rw [map_sub,map_one]; linear_combination -hinv
  have h₂ := residue_ordinate_multiplier red σ inertia r₀ rs (z-1) μ (-z) M
    (sub_ne_zero.mpr hz) hsep hL hM hμ
  simpa [hz₀] using h₂

#print axioms transport_frey_chart
#print axioms residue_ordinate_multiplier
#print axioms wild_ordinate_fixed
#print axioms tame_ordinate_square
end BealCM.FiveFibre
