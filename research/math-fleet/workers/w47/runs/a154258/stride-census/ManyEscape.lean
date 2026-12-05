module

public import FiveEscape
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.IntervalCases

public section

namespace A154258.Strides

/-- One index out of 2|Q|+1 simultaneously avoids a prescribed residue at every
prime, whenever none divides a Fibonacci number at a nonzero index difference. -/
theorem many_escape (Q : Finset ℕ) (prime : ∀ p ∈ Q, Nat.Prime p)
    (bad : ∀ p : ℕ, ZMod p) (s D : ℕ) (hd : D % 2 = 0)
    (hf : ∀ p ∈ Q, ∀ k, 0 < k → k < 2*Q.card+1 → ¬p ∣ Nat.fib (k*D)) :
    ∃ i < 2*Q.card+1, ∀ p ∈ Q, (Nat.fib (s+i*D) : ZMod p) ≠ bad p := by
  classical
  let J := 2*Q.card+1
  let A (p : ℕ) := (Finset.range J).filter (fun i => (Nat.fib (s+i*D) : ZMod p) = bad p)
  have ha (p : ℕ) (hp : p ∈ Q) : (A p).card ≤ 2 := by
    letI : Fact (Nat.Prime p) := ⟨prime p hp⟩
    apply short_fiber s D J (bad p) hd
    intro k hk hJ hzero
    exact hf p hp k hk hJ ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  have hsum : (∑ p ∈ Q, (A p).card) < (Finset.range J).card := calc
    _ ≤ ∑ _p ∈ Q, 2 := Finset.sum_le_sum ha
    _ < _ := by simp [J,Nat.mul_comm]
  obtain ⟨i,hi,h⟩ := A154258.Lifting.simultaneous_escape (Finset.range J) Q A hsum
  exact ⟨i,Finset.mem_range.mp hi,fun p hp hbad => h p hp (Finset.mem_filter.mpr ⟨hi,hbad⟩)⟩

private theorem six_free (p : ℕ) (hp : Nat.Prime p) (hlt : 23 < p) (k : ℕ)
    (hk : 0 < k) (hk' : k < 5) : (Nat.fib (k*6) : ZMod p) ≠ 0 := by
  intro hzero
  have hb := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  let N : ℕ := 2*2*2*2*2*3*3*7*17*19*23
  have divides : Nat.fib (k*6) ∣ N := by interval_cases k <;> decide
  have h := dvd_trans hb divides
  change p ∣ 2*2*2*2*2*3*3*7*17*19*23 at h
  simp only [hp.dvd_mul] at h
  have small (q : ℕ) (hq : 0 < q) (hle : q ≤ 23) : ¬p ∣ q := by
    intro hh
    have := Nat.le_of_dvd hq hh
    omega
  rcases h with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> exact small _ (by decide) (by decide) h

/-- For arbitrary primes larger than 23, every starting index has a common safe
position among s,s+6,s+12,s+18,s+24. The two forbidden values are independent. -/
theorem two_large_escape (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpl : 23 < p) (hql : 23 < q)
    (s : ℕ) (a : ZMod p) (b : ZMod q) :
    ∃ i < 5, (Nat.fib (s+i*6) : ZMod p) ≠ a ∧ (Nat.fib (s+i*6) : ZMod q) ≠ b := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  exact five_escape s 6 a b (by decide) (six_free p hp hpl) (six_free q hq hql)

end A154258.Strides

#print axioms A154258.Strides.many_escape
#print axioms A154258.Strides.two_large_escape
