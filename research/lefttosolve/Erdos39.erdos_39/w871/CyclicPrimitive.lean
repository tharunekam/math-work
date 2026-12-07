module
prelude
import all PrimeOrderFacts
import all PrimeOrderKernel
import all PrefixPrimes
public import Init.Data.Nat.Coprime

public section

namespace Erdos39.CyclicPrimitive

open PrimeOrderKernel

@[expose] def q : Nat := 34500001
@[expose] def period : Nat := 34500000
@[expose] def root : Nat := 11

private theorem binary_value (a n e k v : Nat)
    (he : PrimeOrderFacts.exponent e k=e) (hv : PrimeOrderFacts.residue a n e k=v) :
    a^e%n=v := by
  have h := PrimeOrderFacts.binary_sound a n e k
  rw [he,hv] at h
  exact h

theorem full_period : root^period%q=1 :=
  binary_value root q period 26 1 (by decide) (by decide)

private theorem rejected (r : Nat) (hr : r=2 ∨ r=3 ∨ r=5 ∨ r=23) :
    root^(period/r)%q≠1 := by
  rcases hr with h|h|h|h <;> subst r
  · rw [binary_value root q (period/2) 26 34500000 (by decide) (by decide)]; decide
  · rw [binary_value root q (period/3) 26 27554945 (by decide) (by decide)]; decide
  · rw [binary_value root q (period/5) 26 20854972 (by decide) (by decide)]; decide
  · rw [binary_value root q (period/23) 26 5773031 (by decide) (by decide)]; decide

private theorem two_prime : PrimeDivisors 2 := by
  intro d hd
  have := Nat.le_of_dvd (by decide : 0<2) hd
  have hn : d≠0 := by intro he; subst d; exact (by decide : ¬0∣2) hd
  omega

private theorem coprime_of_miss {x r : Nat} (hp : PrimeDivisors r) (hn : ¬r∣x) :
    Nat.Coprime x r := by
  rcases hp _ (Nat.gcd_dvd_right x r) with h|h
  · exact h
  · have hh := Nat.gcd_dvd_left x r
    rw [h] at hh
    exact False.elim (hn hh)

private theorem factor_cover {x : Nat} (hx : 1<x) (hd : x∣period) :
    2∣x ∨ 3∣x ∨ 5∣x ∨ 23∣x := by
  by_cases h₂ : 2∣x
  · exact Or.inl h₂
  · by_cases h₃ : 3∣x
    · exact Or.inr (Or.inl h₃)
    · by_cases h₅ : 5∣x
      · exact Or.inr (Or.inr (Or.inl h₅))
      · by_cases ht : 23∣x
        · exact Or.inr (Or.inr (Or.inr ht))
        · have p₃ := PrefixPrimes.certify 3 0 (by decide) (by decide) (by decide) (by decide)
          have p₅ := PrefixPrimes.certify 5 0 (by decide) (by decide) (by decide) (by decide)
          have pt := PrefixPrimes.certify 23 1 (by decide) (by decide) (by decide) (by decide)
          have ha := (coprime_of_miss two_prime h₂).pow_right 5
          have hb := (coprime_of_miss p₅ h₅).pow_right 6
          have hc : Nat.Coprime x period :=
            ((ha.mul_right (coprime_of_miss p₃ h₃)).mul_right hb).mul_right (coprime_of_miss pt ht)
          have he := hc.gcd_eq_one
          rw [Nat.gcd_eq_left hd] at he
          omega

private theorem reduced_period {h : Nat} (hpos : 0<h) (hlt : h<period) :
    ¬root^h%q=1 := by
  intro hh
  let d := Nat.gcd period h
  have hd : d∣period := Nat.gcd_dvd_left _ _
  have dh : d∣h := Nat.gcd_dvd_right _ _
  have dsmall := Nat.le_of_dvd hpos dh
  have key : root^d%q=1 := PrimeOrderKernel.gcd_period (by decide : 1<q) period h full_period hh
  have hprod := Nat.div_mul_cancel hd
  have hx : 1<period/d := by
    by_cases zero : period/d=0
    · rw [zero, Nat.zero_mul] at hprod
      have : 0<period := by decide
      omega
    · by_cases one : period/d=1
      · rw [one, Nat.one_mul] at hprod
        omega
      · exact (show ∀ k : Nat, k≠0 → k≠1 → 1<k from by omega) _ zero one
  have impossible (r : Nat) (hr : r=2 ∨ r=3 ∨ r=5 ∨ r=23)
      (hdr : r∣period/d) : False := by
    have hrN : r∣period := Nat.dvd_trans hdr (Nat.div_dvd_of_dvd hd)
    have hrd := (Nat.dvd_div_iff_mul_dvd hd).mp hdr
    rw [Nat.mul_comm d r] at hrd
    obtain ⟨m,hm⟩ := (Nat.dvd_div_iff_mul_dvd hrN).mpr hrd
    apply rejected r hr
    rw [hm, Nat.pow_mul, Nat.pow_mod, key, Nat.one_pow]
    decide
  rcases factor_cover hx (Nat.div_dvd_of_dvd hd) with h|h|h|h
  · exact impossible 2 (by decide) h
  · exact impossible 3 (by decide) h
  · exact impossible 5 (by decide) h
  · exact impossible 23 (by decide) h

/-- Powers of 11 give distinct classes throughout the full multiplicative cycle. -/
theorem powers_injective {i j : Nat} (hi : i<period) (hj : j<period)
    (he : root^i%q=root^j%q) : i=j := by
  have ordered (u v : Nat) (huv : u<v) (hv : v<period) (h : root^u%q=root^v%q) : False := by
    have hplus : root^(u+(period-u))%q=root^(v+(period-u))%q := by
      rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod (root^u), Nat.mul_mod (root^v), h]
    rw [show u+(period-u)=period by omega,
        show v+(period-u)=period+(v-u) by omega, Nat.pow_add,
        PrimeOrderKernel.product_of_one full_period, full_period] at hplus
    exact reduced_period (by omega) (by omega) hplus.symm
  by_cases h : i<j
  · exact False.elim (ordered i j h hj he)
  · by_cases k : j<i
    · exact False.elim (ordered j i k hi he.symm)
    · omega

end Erdos39.CyclicPrimitive
