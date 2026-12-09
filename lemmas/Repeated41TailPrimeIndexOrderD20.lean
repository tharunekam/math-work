import Repeated41TailOrdinaryOrderD20
import Repeated41TailDistinctRootSetsD20

namespace Repeated41TailPrimeIndexOrderD20

open Repeated41Tail1913Structure Repeated41TailRows

private theorem candidates {m d : ℕ} (hd : d.Prime) (hm : m ∣ 4*d) :
    m ∣ 2*d ∨ m ∣ 4 ∨ m = 4*d := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
  rcases (Nat.dvd_prime hd).mp hb with rfl | rfl
  · exact Or.inr (Or.inl (by simpa using ha))
  have hh := Nat.mem_divisors.mpr ⟨ha, by decide⟩
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inl (dvd_refl _)
  · exact Or.inr (Or.inr rfl)

private theorem root_not_two {d p : ℕ} (hd : d.Prime) (factor : p ∣ 4 ^ d + 1) : p ≠ 2 := by
  rintro rfl
  have h := Nat.mod_eq_zero_of_dvd factor
  rw [Nat.add_mod, Nat.pow_mod, show 4 % 2 = 0 by decide, zero_pow hd.ne_zero] at h
  contradiction

private theorem root_not_three {d p : ℕ} (factor : p ∣ 4 ^ d + 1) : p ≠ 3 := by
  rintro rfl
  have h := Nat.mod_eq_zero_of_dvd factor
  rw [Nat.add_mod, Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow] at h
  contradiction

private theorem two_nonzero {d p : ℕ} (hd : d.Prime) (hp : p.Prime)
    (factor : p ∣ 4 ^ d + 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h))
  exact ((Nat.dvd_prime Nat.prime_two).mp this).elim hp.ne_one (root_not_two hd factor)

/-- Every non-5 prime root at a prime index has full multiplicative order 4d for the residue 2. -/
theorem order_two_eq {d p : ℕ} (hd : d.Prime) (hp : p.Prime) (nf : p ≠ 5)
    (factor : p ∣ 4 ^ d + 1) : orderOf (2 : ZMod p) = 4*d := by
  have halfpow : (2 : ZMod p) ^ (2*d) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) p).mpr factor
    push_cast at h
    rw [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num]
    exact eq_neg_of_add_eq_zero_left h
  have full : (2 : ZMod p) ^ (4*d) = 1 := by
    rw [show 4*d = (2*d)*2 by omega, pow_mul, halfpow]
    norm_num
  rcases candidates hd (orderOf_dvd_iff_pow_eq_one.mpr full) with half | four | all
  · have h := halfpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp half)
    exact False.elim (two_nonzero hd hp factor (by linear_combination -h))
  · have hz : (15 : ZMod p) = 0 := by linear_combination (orderOf_dvd_iff_pow_eq_one.mp four)
    have div : p ∣ 3*5 := (ZMod.natCast_eq_zero_iff 15 p).mp (by simpa only [Nat.cast_ofNat] using hz)
    rcases hp.dvd_mul.mp div with h | h
    · exact False.elim (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).elim hp.ne_one (root_not_three factor))
    · exact False.elim (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).elim hp.ne_one nf)
  · exact all

/-- Fermat's theorem gives the uniform progression 1 modulo 4d. -/
theorem four_mul_dvd {d p : ℕ} (hd : d.Prime) (hp : p.Prime) (nf : p ≠ 5)
    (factor : p ∣ 4 ^ d + 1) : 4*d ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← order_two_eq hd hp nf factor]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one (two_nonzero hd hp factor))

/-- For ordinary prime roots above 15, the unique supplier of 3 strengthens the progression to 12d. -/
theorem ordinary_progression {u d p : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (hd : d.Prime) (hp : p.Prime) (large : 15 < p) (ordinary_p : ordinary p)
    (factor : p ∣ 4 ^ d + 1) : 12*d ∣ p-1 := by
  have step := four_mul_dvd hd hp (by omega) factor
  have no3p : ¬3 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have anchor := (Repeated41TailOrdinaryOrderD20.excludes_anchor_successors laws large ordinary_p).1
  have three : 3 ∣ p-1 := by omega
  have d3 : 3 ≠ d := by
    rintro rfl
    change p ∣ 5*13 at factor
    rcases hp.dvd_mul.mp factor with five | thirteen
    · have := Nat.le_of_dvd (by decide : 0 < 5) five
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 13) thirteen
      omega
  have cop : Nat.Coprime 3 (4*d) :=
    (by decide : Nat.Coprime 3 4).mul_right ((Nat.coprime_primes (by decide) hd).mpr d3)
  rw [show 12*d = 3*(4*d) by omega]
  exact cop.mul_dvd_of_dvd_of_dvd three step

/-- Two distinct ordinary primes are forced for each chosen large prime divisor of the half-exponent.
Each witness's index is recovered from its order and its predecessor lies in the 12d progression. -/
theorem ordinary_roots_per_index {u : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (T : Finset ℕ) (indices : ∀ d ∈ T, d.Prime ∧ 2657 ≤ d ∧ d ∣ u) :
    ∃ S : Finset ℕ, S.card = 2*T.card ∧ ∀ p ∈ S, p.Prime ∧ p ≠ 5 ∧ ordinary p ∧
      ∃ d ∈ T, p ∣ 4 ^ d + 1 ∧ orderOf (2 : ZMod p) = 4*d ∧ 12*d ∣ p-1 := by
  obtain ⟨S, card, members⟩ := Repeated41TailDistinctRootSetsD20.two_roots_per_index T
    (fun d hd => ⟨(indices d hd).1, (indices d hd).2.1⟩)
  refine ⟨S, card, ?_⟩
  intro p mem
  obtain ⟨prime, nf, d, hd, factor⟩ := members p mem
  obtain ⟨prime_d, lower, supports⟩ := indices d hd
  have step := four_mul_dvd prime_d prime nf factor
  have pos : 0 < p - 1 := by have := prime.two_le; omega
  have sz := Nat.le_of_dvd pos step
  have outside : p ∉ anchors := by
    intro hin
    have all : anchors.all (fun q => decide (q ≤ 8191)) = true := by decide
    have bound : p ≤ 8191 := of_decide_eq_true (List.all_eq_true.mp all p hin)
    omega
  have ho := laws.seed p ⟨Nat.prime_def.mp prime, outside⟩ (Repeated41TailOddMultiplier.lift factor supports laws.odd)
  exact ⟨prime, nf, ho, d, hd, factor, order_two_eq prime_d prime nf factor,
    ordinary_progression laws prime_d prime (by omega) ho factor⟩

#print axioms order_two_eq
#print axioms four_mul_dvd
#print axioms ordinary_progression
#print axioms ordinary_roots_per_index
end Repeated41TailPrimeIndexOrderD20
