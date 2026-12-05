module

public import ShiftBits
public import PeriodicMask
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace A154258.Bits

/-- For this divisor, only its own position may belong to both the prime and divisor masks. -/
def factorTest (P B q : Nat) : Bool :=
  if q < 2 then true else
    let k := B.log2 + 1 - q.log2
    decide (B < q * 2^k ∧ ((P &&& PrimeMask.mask q k) ||| 2^q) = 2^q)

/-- Each marked position is an odd prime given the finite divisor tests. -/
theorem oddPrime_of_checked {P B qs p : Nat}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (hcut : B < qs^2) (checked : (List.range qs).all (factorTest P B) = true)
    (hb : p ≤ B) (hp : P.testBit p = true) : p.Prime ∧ Odd p := by
  have hp2 : 2 ≤ p := by
    by_contra! h
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · simp [h0] at hp
    · simp [h1] at hp
  have hprime : p.Prime := by
    by_contra hn
    let q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hsq : q^2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
    have hql : q < qs := by
      by_contra! h
      have hle : qs^2 ≤ q^2 := Nat.pow_le_pow_left h 2
      omega
    have htest := List.all_eq_true.mp checked q (List.mem_range.mpr hql)
    have hnq : ¬ q < 2 := Nat.not_lt.mpr hq.two_le
    simp only [factorTest, if_neg hnq, decide_eq_true_eq] at htest
    have mark := (PrimeMask.testBit_mask_of_lt hq.pos (Nat.lt_of_le_of_lt hb htest.1)).2
      (Nat.minFac_dvd p)
    have he : q = p := only_factor_bit htest.2 hp mark
    exact hn (he ▸ hq)
  exact ⟨hprime,hprime.odd_of_ne_two (by intro he; subst p; simp [h2] at hp)⟩

def validRow (row : Nat × Nat × Nat) : Bool :=
  let s := row.2.1
  let t := row.2.2
  decide (1 < s ∧ 1 < t ∧ (Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1) ∧
    Nat.fib s + Nat.fib t ^ 2 = row.1)

/-- Certify the exact representation over a whole finite interval using bit operations. -/
theorem finite_of_bit_certificate {P B qs n : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (hcut : B < qs^2) (checked : (List.range qs).all (factorTest P B) = true)
    (hrows : rows.all validRow = true)
    (cover : ((shiftedUnion P (rows.map Prod.fst) ||| (2^5-1)) &&& (2^(B+1)-1)) =
      2^(B+1)-1) (hn : 5 ≤ n) (hB : n ≤ B) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  obtain ⟨u,hu,hun,hp⟩ := witness_of_shiftedUnion (interval_bits cover hn hB)
  obtain ⟨⟨v,s,t⟩,hm,he⟩ := List.mem_map.mp hu
  change v = u at he
  subst v
  have har := List.all_eq_true.mp hrows (u,s,t) hm
  change decide (1 < s ∧ 1 < t ∧ (Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1) ∧
    Nat.fib s + Nat.fib t ^ 2 = u) = true at har
  obtain ⟨hs,ht,ho,hu'⟩ := of_decide_eq_true har
  obtain ⟨hpr,hodd⟩ := oddPrime_of_checked h0 h1 h2 hcut checked (by omega : n-u ≤ B) hp
  exact ⟨n-u,s,t,hpr,hodd,hs,ht,ho.imp Nat.odd_iff.mpr Nat.odd_iff.mpr,by omega⟩

end A154258.Bits

#print axioms A154258.Bits.oddPrime_of_checked
#print axioms A154258.Bits.finite_of_bit_certificate
