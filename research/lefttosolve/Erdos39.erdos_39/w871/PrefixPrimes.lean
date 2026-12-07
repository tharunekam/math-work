module
prelude
public import PrimeOrderKernel
public import Init.Data.List.Range
public import Init.Data.List.Lemmas

public section

namespace Erdos39.PrefixPrimes

open PrimeOrderKernel

/-- A direct list of small odd trial divisors suffices for each prefix modulus. -/
private def checks (n size : Nat) : Bool :=
  (List.range' 3 size 2).all fun d => n%d != 0

private theorem certify (n size : Nat) (hn : 1<n) (hodd : n%2=1)
    (hsize : n < (3+2*size)*(3+2*size)) (h : checks n size=true) : PrimeDivisors n := by
  have large (x : Nat) (hx : x∣n) (hx₁ : 1<x) : 3+2*size≤x := by
    have odd : x%2≠0 := by
      intro even
      have hf := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) hx)
      omega
    by_cases hs : x<3+2*size
    · have hmem : x∈List.range' 3 size 2 := (List.mem_range').mpr
        ⟨(x-3)/2, by omega, by omega⟩
      have hf := (List.all_eq_true.mp h) x hmem
      change (n%x != 0)=true at hf
      rw [Nat.mod_eq_zero_of_dvd hx] at hf
      contradiction
    · omega
  intro d hd
  obtain ⟨b,he⟩ := hd
  by_cases h₁ : d=1
  · exact Or.inl h₁
  · by_cases h₂ : b=1
    · subst b; rw [Nat.mul_one] at he; exact Or.inr he.symm
    · have hd₂ : 1<d := by
        by_cases h : d=0
        · subst d; simp only [Nat.zero_mul] at he; omega
        · omega
      have hb₂ : 1<b := by
        by_cases h : b=0
        · subst b; simp only [Nat.mul_zero] at he; omega
        · omega
      have hh := Nat.mul_le_mul (large d ⟨b,he⟩ hd₂)
        (large b ⟨d,he.trans (Nat.mul_comm d b)⟩ hb₂)
      omega

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem ordinary67 : PrimeDivisors 67 :=
  certify 67 3 (by decide) (by decide) (by decide) (by decide)

theorem ordinary3067 : PrimeDivisors 3067 :=
  certify 3067 27 (by decide) (by decide) (by decide) (by decide)

theorem cyclic34500001 : PrimeDivisors 34500001 :=
  certify 34500001 2936 (by decide) (by decide) (by decide) (by decide)

end Erdos39.PrefixPrimes
