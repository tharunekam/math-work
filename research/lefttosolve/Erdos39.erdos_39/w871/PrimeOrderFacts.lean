module
prelude
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow
public import Init.RCases
public import Init.ByCases
public import Init.Omega

public section

namespace Erdos39.PrimeOrderFacts

private def clear (n start : Nat) : Nat → Bool
  | 0 => !(n%start==0)
  | k+1 => clear n start k && clear n (start+2*2^k) k

private theorem clear_sound {n start : Nat} (k i : Nat) (hi : i<2^k)
    (h : clear n start k=true) : n%(start+2*i)≠0 := by
  induction k generalizing i start with
  | zero =>
    have hz : i=0 := by simpa only [Nat.pow_zero, Nat.lt_one_iff] using hi
    subst i
    simpa [clear] using h
  | succ k ih =>
    have hs : clear n start k=true ∧ clear n (start+2*2^k) k=true := by
      simpa only [clear, Bool.and_eq_true] using h
    rw [Nat.pow_succ] at hi
    by_cases hlow : i<2^k
    · exact ih i hlow hs.1
    · have htail := ih (i-2^k) (by omega) hs.2
      rw [show (start+2*2^k)+2*(i-2^k)=start+2*i by omega] at htail
      exact htail

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem base_trial : clear 1297847 3 10=true := by decide

theorem small_prime (d : Nat) (hd : d∣1297847) : d=1 ∨ d=1297847 := by
  have exclude (x : Nat) (hx : x∣1297847) (hx2 : 1<x) (hxs : x≤2049) : False := by
    have heven : x%2≠0 := by
      intro h
      have hb := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hx
      exact (by decide : ¬2∣1297847) hb
    have hclear := clear_sound 10 ((x-3)/2) (by change (x-3)/2<1024; omega) base_trial
    rw [show 3+2*((x-3)/2)=x by omega] at hclear
    exact hclear (Nat.mod_eq_zero_of_dvd hx)
  obtain ⟨b,hb⟩ := hd
  by_cases h₁ : d=1
  · exact Or.inl h₁
  · by_cases h₂ : b=1
    · subst b; rw [Nat.mul_one] at hb
      exact Or.inr hb.symm
    · have hd2 : 1<d := by
        by_cases h : d=0
        · subst d; simp only [Nat.zero_mul] at hb; omega
        · omega
      have hb2 : 1<b := by
        by_cases h : b=0
        · subst b; simp only [Nat.mul_zero] at hb; omega
        · omega
      by_cases hsmall : d≤2049
      · exact False.elim (exclude d ⟨b,hb⟩ hd2 hsmall)
      · by_cases hsmall' : b≤2049
        · exact False.elim (exclude b ⟨d,hb.trans (Nat.mul_comm d b)⟩ hb2 hsmall')
        · have hlarge := Nat.mul_le_mul (show 2050≤d by omega) (show 2050≤b by omega)
          omega

private theorem square {a e n v : Nat} (h : a^e%n=v) :
    a^(2*e)%n=(v*v)%n := by
  rw [show 2*e=e+e by omega, Nat.pow_add, Nat.mul_mod, h]

private theorem square_mul {a e n v r : Nat} (h : a^e%n=v) (hr : a%n=r) :
    a^(2*e+1)%n=((v*v%n)*r)%n := by
  rw [Nat.pow_succ, Nat.mul_mod, square h, hr]

/-- The low bits of e encode a short repeated-squaring certificate. -/
private def exponent (bits : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if bits%2=0 then 2*exponent (bits/2) k else 2*exponent (bits/2) k+1

private def residue (a n bits : Nat) : Nat → Nat
  | 0 => 1%n
  | k+1 =>
    let v := residue a n (bits/2) k
    if bits%2=0 then (v*v)%n else ((v*v%n)*(a%n))%n

private theorem binary_sound (a n bits k : Nat) :
    a^(exponent bits k)%n=residue a n bits k := by
  induction k generalizing bits with
  | zero => simp only [exponent, residue, Nat.pow_zero]
  | succ k ih =>
    by_cases h : bits%2=0
    · simp only [exponent, residue, h, if_true]
      exact square (ih (bits/2))
    · simp only [exponent, residue, h, if_false]
      exact square_mul (ih (bits/2)) rfl

private theorem binary_certificate (a n e k : Nat)
    (bits : exponent e k=e) (val : residue a n e k=1) : a^e%n=1 := by
  have h := binary_sound a n e k
  rw [bits, val] at h
  exact h

theorem first_power : 64^1297847%7787083=1 :=
  binary_certificate 64 7787083 1297847 21 (by decide) (by decide)

theorem second_power : 255556773^7787083%327057487=1 :=
  binary_certificate 255556773 327057487 7787083 23 (by decide) (by decide)

theorem third_power : 410944024972117^327057487%775000000000019=1 :=
  binary_certificate 410944024972117 775000000000019 327057487 29 (by decide) (by decide)

end Erdos39.PrimeOrderFacts
