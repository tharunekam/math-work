import W34TwoDivisibility
import W34HallReduction

/-!
# Vanishing at all admissible two-power character orders

After removing twice the two amplitudes and four times the doubled ones,
the recurrence reduces to zero equal to one in characteristic two.
-/

open scoped ComplexConjugate

namespace W34TwoPrimary

open W34GroupSigned W34GroupFourier W34HallCharacters W34HallReduction
open W34TwoHistogram W34TwoDivisibility

theorem recurrence_two_contradiction {R K : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [CommRing K] [Nontrivial K] [CharP K 2] (φ : R →+* K)
    {m x x' y y' : R} (hm : (2:R) ∣ m)
    (hx : (2:R) ∣ x) (hx' : (2:R) ∣ x') (hy : (4:R) ∣ y) (hy' : (4:R) ∣ y')
    (hr : y*y'=(x*x'-(2*m-2))^2) : False := by
  obtain ⟨k,rfl⟩ := hm
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hx'
  obtain ⟨c,rfl⟩ := hy
  obtain ⟨d,rfl⟩ := hy'
  have hc : 4*(c*d) = (2*(a*b-k)+1)^2 := by
    apply mul_left_cancel₀ (show (4:R)≠0 by norm_num)
    linear_combination hr
  have he := congrArg φ hc
  have ht : (2:K)=0 := CharP.ofNat_eq_zero K 2
  have hf : (4:K)=0 := by
    calc
      (4:K)=2+2 := by norm_num
      _=0 := by rw [ht,zero_add]
  have hh : (0:K)=1 := by
    simpa only [map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,ht,hf,zero_mul,
      zero_add,one_pow] using he
  exact zero_ne_one hh

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem ampStar_eq_zero_of_amp_eq_zero (A : Finset G) (χ : AddChar G ℂ)
    (h : amplitude A χ=0) : ampStar A χ=0 := by
  apply emb_injective
  rw [emb_ampStar,h,map_zero,map_zero]

theorem ampStar_principal (A : Finset G) : ampStar A (0 : AddChar G ℂ) = (A.card : OInt) := by
  apply emb_injective
  rw [emb_ampStar,amplitude_zero,map_natCast,map_natCast]

theorem amplitude_vanish_of_two_power [DecidableEq G] {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) (h4 : 4 ∣ A.card) :
    ∀ n : ℕ, 2^n ∣ A.card → ∀ χ : AddChar G ℂ, (2^n) • χ=0 → χ≠0 → amplitude A χ=0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro _ χ hann hχ
    exact (hχ (by simpa only [pow_zero,one_smul] using hann)).elim
  | succ n ih =>
    intro hd χ hann hχ
    have hd' : 2*(2^n) ∣ A.card := by simpa only [pow_succ,Nat.mul_comm] using hd
    have hn : 2^n ∣ A.card := (dvd_mul_left _ _).trans hd'
    have hψ : (2^n) • (χ+χ)=0 := by
      simpa only [pow_succ,mul_smul,two_nsmul] using hann
    have hv (k : ℕ) (_ : k < 2^n) (hk : k • (χ+χ) ≠ 0) :
        amplitude A (k • (χ+χ))=0 := by
      refine ih hn _ ?_ hk
      rw [smul_comm (2^n) k,hψ]
      exact nsmul_zero k
    have he := two_dvd_amplitudes_of_even_square_fibers A χ
      (fun b _ => even_value_fibers A (χ+χ) (pow_pos (by decide) n) hψ hv hd' b)
    have hm4 : (4:OInt) ∣ (A.card:OInt) := by
      obtain ⟨c,hc⟩ := h4
      exact ⟨(c:OInt), by rw [hc]; push_cast; ring⟩
    have hm2 : (2:OInt) ∣ (A.card:OInt) := dvd_trans (show (2:OInt) ∣ 4 from
      ⟨2,by norm_num⟩) hm4
    have hdiv : (4:OInt) ∣ amp A (χ+χ) ∧ (4:OInt) ∣ ampStar A (χ+χ) := by
      by_cases hp : χ+χ=0
      · rw [hp,amp_principal,ampStar_principal]
        exact ⟨hm4,hm4⟩
      · have hz := ih hn _ hψ hp
        have hz' : amp A (χ+χ)=0 := emb_injective (by rw [emb_amp,hz,map_zero])
        rw [hz',ampStar_eq_zero_of_amp_eq_zero A _ hz]
        exact ⟨dvd_zero _,dvd_zero _⟩
    obtain ⟨Q,hQ,hpQ⟩ := exists_residue_ideal OInt 2
    let _ : Q.IsMaximal := hQ
    let _ : CharP (OInt ⧸ Q) 2 := hpQ
    by_contra hnon
    have hnon' : amp A χ≠0 := by
      intro hz
      exact hnon (by rw [← emb_amp,hz,map_zero])
    exact recurrence_two_contradiction (Ideal.Quotient.mk Q) hm2 he.1 he.2 hdiv.1 hdiv.2
      (amp_recurrence hB3 hS hχ hnon')

end W34TwoPrimary
