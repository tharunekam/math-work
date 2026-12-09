import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Repeated41TailWingArithmeticD20
import Repeated41Tail1913Structure


namespace Repeated41TailWingPrimeSupportD20

open Repeated41TailWingArithmeticD20 Repeated41Tail1913Structure Repeated41TailRows

/-- Every prime factor of a witnessed integer fails the period divisibility
that would necessarily hold for the base prime in a prime power. -/
theorem no_fermat_alignment {n p : ℕ} (h : Witness n) (hp : p.Prime) (hd : p ∣ n) :
    ¬ p - 1 ∣ n - 1 := by
  intro align
  have cop : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro hh
    have div := Nat.mod_eq_zero_of_dvd (dvd_trans hh hd)
    have hr := h.2.1
    omega)
  obtain ⟨j, hj⟩ := align
  have fermat : 3 ^ (n - 1) ≡ 1 [MOD p] := by
    rw [hj, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hp cop).pow j
  have reduced : residue n ≡ 1 [MOD p] := by
    change residue n % p = 1 % p
    rw [residue_correct h, Nat.mod_mod_of_dvd _ hd]
    exact fermat
  have positive : 0 < residue n := by
    by_contra! hz
    have hz0 : residue n = 0 := by omega
    change residue n % p = 1 % p at reduced
    rw [hz0, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at reduced
    contradiction
  have factor : p ∣ Nat.gcd n (residue n + n - 1) := by
    apply Nat.dvd_gcd hd
    rw [show residue n + n - 1 = (residue n - 1) + n by omega]
    exact dvd_add reduced.symm.dvd' hd
  rw [h.2.2.2] at factor
  exact hp.not_dvd_one factor

theorem multiple_prime_factors {n : ℕ} (h : Witness n) : n.primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le h.1).mp
  intro power
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff n).mp power
  have aligned : 1 ≡ p [MOD p-1] := (Nat.modEq_iff_dvd' hp.one_lt.le).2 (dvd_refl _)
  have hpN : p ∣ n := he ▸ dvd_pow_self p hk.ne'
  apply no_fermat_alignment h hp hpN
  rw [← he]
  simpa only [one_pow] using (aligned.pow k).dvd'

def OrdinaryWings (ordinary : ℕ → Prop) (a b : ℕ) : Prop :=
  a.primeFactors.Nontrivial ∧ b.primeFactors.Nontrivial ∧
    Disjoint a.primeFactors b.primeFactors ∧
    ∀ p ∈ a.primeFactors ∪ b.primeFactors, ordinary p

private def missesAnchors (n : ℕ) := anchors.all (fun q => decide (n % q ≠ 0))

private theorem supported_pair {ordinary : ℕ → Prop} {u d a b : ℕ}
    (L : Laws u ordinary) (hd : d ∣ u)
    (left : Witness a) (right : Witness b) (pair : 5*a*b = 4^d+1)
    (cg : Nat.gcd a b = 1) (ha : missesAnchors a = true) (hb : missesAnchors b = true) :
    OrdinaryWings ordinary a b := by
  refine ⟨multiple_prime_factors left, multiple_prime_factors right, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro p hpa hpb
    have hh := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [cg] at hh
    exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hh
  · intro p hp
    have inject (n : ℕ) (hpn : p ∈ n.primeFactors) (avoid : missesAnchors n = true)
        (hdiv : n ∣ 4^d + 1) : ordinary p := by
      have prime := Nat.prime_of_mem_primeFactors hpn
      have divides := Nat.dvd_of_mem_primeFactors hpn
      apply L.seed p ⟨⟨prime.two_le, fun _ h => (Nat.dvd_prime prime).mp h⟩, ?_⟩
        (Repeated41TailOddMultiplier.lift (dvd_trans divides hdiv) hd L.odd)
      intro inAnchor
      exact (of_decide_eq_true (List.all_eq_true.mp avoid p inAnchor)) (Nat.mod_eq_zero_of_dvd divides)
    rcases Finset.mem_union.mp hp with ma | mb
    · apply inject a ma ha
      rw [← pair]
      exact ⟨5*b, by ac_rfl⟩
    · apply inject b mb hb
      rw [← pair]
      exact ⟨5*a, by ac_rfl⟩

set_option exponentiation.threshold 6000

/-- If 2657 divides the half-exponent, its coprime normalized wings contain
disjoint sets of ordinary primes, each with at least two elements. -/
theorem four_ordinary_2657 {ordinary : ℕ → Prop} {u : ℕ} (L : Laws u ordinary) (hd : 2657 ∣ u) :
    OrdinaryWings ordinary left2657 right2657 :=
  supported_pair L hd witness_left2657 witness_right2657 components2657.1 components2657.2.1
    (by decide +kernel) (by decide +kernel)

/-- The analogous four distinct ordinary factors at the other exceptional index. -/
theorem four_ordinary_2659 {ordinary : ℕ → Prop} {u : ℕ} (L : Laws u ordinary) (hd : 2659 ∣ u) :
    OrdinaryWings ordinary left2659 right2659 :=
  supported_pair L hd witness_left2659 witness_right2659 components2659.1 components2659.2.1
    (by decide +kernel) (by decide +kernel)

end Repeated41TailWingPrimeSupportD20

#print axioms Repeated41TailWingPrimeSupportD20.no_fermat_alignment
#print axioms Repeated41TailWingPrimeSupportD20.multiple_prime_factors
#print axioms Repeated41TailWingPrimeSupportD20.four_ordinary_2657
#print axioms Repeated41TailWingPrimeSupportD20.four_ordinary_2659
