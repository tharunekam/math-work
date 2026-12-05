import W34HallReduction
import W34SignedTransform

/-!
# Hall prime twists of amplitudes of a perfect signed support

All character values and conjugates lie in the integral closure of the integers
in the complex numbers. The characteristic-p reduction is chosen above (p).
-/

open scoped BigOperators ComplexConjugate

namespace W34HallCharacters

open W34GroupSigned W34GroupFourier W34SignedTransform W34HallReduction

abbrev OInt := integralClosure ℤ ℂ

noncomputable def emb : OInt →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom

theorem emb_injective : Function.Injective emb := Subtype.val_injective

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def value (χ : AddChar G ℂ) (a : G) : OInt :=
  ⟨χ a, by
    apply IsIntegral.of_pow (n := Fintype.card G) Fintype.card_pos
    rw [← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, χ.map_zero_eq_one]
    exact isIntegral_one⟩

noncomputable def amp (A : Finset G) (χ : AddChar G ℂ) : OInt :=
  ∑ a ∈ A, value χ a

noncomputable def ampStar (A : Finset G) (χ : AddChar G ℂ) : OInt :=
  ∑ a ∈ A, value χ (-a)

theorem emb_value (χ : AddChar G ℂ) (a : G) : emb (value χ a) = χ a := rfl

theorem emb_amp (A : Finset G) (χ : AddChar G ℂ) :
    emb (amp A χ) = amplitude A χ := by simp only [amp, map_sum, emb_value, amplitude]

theorem emb_ampStar (A : Finset G) (χ : AddChar G ℂ) :
    emb (ampStar A χ) = conj (amplitude A χ) := by
  simp only [ampStar, map_sum, emb_value, amplitude, AddChar.map_neg_eq_conj]

theorem amp_principal (A : Finset G) : amp A (0 : AddChar G ℂ) = (A.card : OInt) := by
  apply emb_injective
  rw [emb_amp, amplitude_zero, map_natCast]

theorem amp_add_nsmul (A : Finset G) (α β : AddChar G ℂ) (k : ℕ) :
    amp A (k • (α+β)) = ∑ a ∈ A, (value α a * value β a)^k := by
  apply emb_injective
  simp only [emb_amp, amplitude, AddChar.nsmul_apply, AddChar.add_apply,
    map_sum, map_pow, map_mul, emb_value]

theorem amp_nsmul (A : Finset G) (β : AddChar G ℂ) (k : ℕ) :
    amp A (k • β) = ∑ a ∈ A, (value β a)^k := by
  apply emb_injective
  simp only [emb_amp, amplitude, AddChar.nsmul_apply, map_sum, map_pow, emb_value]

theorem residue_twist {K : Type*} [CommRing K] [IsDomain K] {p n : ℕ} [Fact p.Prime] [CharP K p]
    (φ : OInt →+* K) (A : Finset G) {α : AddChar G ℂ} (β : AddChar G ℂ)
    (hα : (p^n) • α = 0) (k : ℕ) :
    φ (amp A (k • (α+β))) = φ (amp A (k • β)) := by
  rw [amp_add_nsmul, amp_nsmul]
  refine reduced_twisted_sum φ A (value α) (value β) (n := n) ?_ k
  intro a _
  apply emb_injective
  rw [map_pow, emb_value, map_one, ← AddChar.nsmul_apply, hα, AddChar.zero_apply]

omit [Fintype G] in
theorem complex_power (A : Finset G) (χ : AddChar G ℂ) :
    (power A χ : ℂ) = amplitude A χ * conj (amplitude A χ) := by
  rw [power, pow_two, Complex.norm_mul_self_eq_normSq, Complex.mul_conj]

theorem amp_recurrence [DecidableEq G] {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) {χ : AddChar G ℂ} (hχ : χ ≠ 0)
    (hx : amp A χ ≠ 0) :
    amp A (χ+χ) * ampStar A (χ+χ) =
      (amp A χ * ampStar A χ - (2*(A.card : OInt)-2))^2 := by
  apply emb_injective
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_natCast, emb_amp, emb_ampStar]
  have hx' : amplitude A χ ≠ 0 := by
    intro hz
    apply hx
    apply emb_injective
    rw [emb_amp, hz, map_zero]
  have hr := congrArg Complex.ofReal (perfect_recurrence hB3 hS hχ hx')
  push_cast at hr
  rw [complex_power, complex_power] at hr
  exact hr

theorem amplitude_vanish_of_prime_twist_or_principal [DecidableEq G] {A : Finset G}
    (hB3 : IsB3 A) (hS : signedSupport A = Finset.univ)
    {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hm : p ∣ A.card)
    {α β : AddChar G ℂ} (hα : (p^n) • α = 0) (hχ : α+β ≠ 0)
    (hb : β = 0 ∨ amplitude A β = 0)
    (hb2 : β+β = 0 ∨ amplitude A (β+β) = 0) :
    amplitude A (α+β) = 0 := by
  classical
  obtain ⟨Q,hQ,hpQ⟩ := exists_residue_ideal OInt p
  let _ : Q.IsMaximal := hQ
  let _ : CharP (OInt ⧸ Q) p := hpQ
  let φ : OInt →+* (OInt ⧸ Q) := Ideal.Quotient.mk Q
  have hz (χ : AddChar G ℂ) (h : amplitude A χ = 0) : amp A χ = 0 := by
    apply emb_injective
    rw [emb_amp, h, map_zero]
  have hr (ψ : AddChar G ℂ) (h : ψ=0 ∨ amplitude A ψ=0) : φ (amp A ψ)=0 := by
    rcases h with rfl | hz'
    · rw [amp_principal,map_natCast]
      exact (CharP.cast_eq_zero_iff _ p _).mpr hm
    · rw [hz _ hz',map_zero]
  have hβQ := And.intro (hr β hb) (hr (β+β) hb2)
  have hx : φ (amp A (α+β)) = 0 := calc
    _ = φ (amp A β) := by
      simpa only [one_smul] using residue_twist (K := OInt ⧸ Q) φ A β hα 1
    _ = 0 := hβQ.1
  have hy : φ (amp A ((α+β)+(α+β))) = 0 := calc
    _ = φ (amp A (β+β)) := by
      simpa only [two_nsmul] using residue_twist (K := OInt ⧸ Q) φ A β hα 2
    _ = 0 := hβQ.2
  have he : amp A (α+β)=0 := vanish_of_reduced_recurrence (R := OInt) (K := OInt ⧸ Q)
    (p := p) (m := A.card) φ hp hm (x := amp A (α+β)) (y := amp A ((α+β)+(α+β)))
    (x' := ampStar A (α+β)) (y' := ampStar A ((α+β)+(α+β))) hx hy
    (amp_recurrence hB3 hS hχ)
  rw [← emb_amp, he, map_zero]

theorem amplitude_vanish_of_prime_twist [DecidableEq G] {A : Finset G}
    (hB3 : IsB3 A) (hS : signedSupport A = Finset.univ)
    {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hm : p ∣ A.card)
    {α β : AddChar G ℂ} (hα : (p^n) • α = 0) (hχ : α+β ≠ 0)
    (hβ : β = 0 ∨ (amplitude A β = 0 ∧ amplitude A (β+β) = 0)) :
    amplitude A (α+β) = 0 := by
  rcases hβ with rfl | ⟨hb,hb2⟩
  · exact amplitude_vanish_of_prime_twist_or_principal hB3 hS hp hm hα hχ
      (Or.inl rfl) (Or.inl (zero_add _))
  · exact amplitude_vanish_of_prime_twist_or_principal hB3 hS hp hm hα hχ
      (Or.inr hb) (Or.inr hb2)

end W34HallCharacters
