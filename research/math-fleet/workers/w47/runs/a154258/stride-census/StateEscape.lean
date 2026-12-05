module

public import FiveEscape
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.IntervalCases

public section

namespace A154258.Strides

/-- Two equal Fibonacci states at distance d force the complete state to return
to (0,1) at d, by running the recurrence backwards. -/
private theorem equal_state_pair {R : Type*} [CommRing R] (a d : ℕ) :
    (Nat.fib (a+d) : R) = (Nat.fib a : R) →
    (Nat.fib (a+d+1) : R) = (Nat.fib (a+1) : R) →
      (Nat.fib d : R) = 0 ∧ (Nat.fib (d+1) : R) = 1 := by
  induction a with
  | zero => intro h g; simpa using And.intro h g
  | succ a ih =>
    intro hx hy
    have hx' : (Nat.fib (a+d+1) : R) = (Nat.fib (a+1) : R) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm a 1 d] using hx
    have hy' : (Nat.fib (a+d+2) : R) = (Nat.fib (a+2) : R) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm a 1 d, Nat.add_assoc] using hy
    rw [Nat.fib_add_two, Nat.fib_add_two, Nat.cast_add, Nat.cast_add] at hy'
    exact ih (by linear_combination hy' - hx') hx'

/-- A full state return modulo p is detected by a single integer gcd. -/
theorem return_dvd_gcd (p a d : ℕ)
    (hx : (Nat.fib (a+d) : ZMod p) = (Nat.fib a : ZMod p))
    (hy : (Nat.fib (a+d+1) : ZMod p) = (Nat.fib (a+1) : ZMod p)) :
    p ∣ (Nat.fib d).gcd (Nat.fib (d+1)-1) := by
  obtain ⟨hz,ho⟩ := equal_state_pair a d hx hy
  have hpos : 1 ≤ Nat.fib (d+1) := Nat.fib_pos.mpr (by omega)
  apply Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub hpos, Nat.cast_one, ho, sub_self]

/-- No repeated state in a short even-stride fiber implies at most two hits. -/
theorem short_fiber_by_gcd (p : ℕ) (hp : p.Prime) (s D J : ℕ) (bad : ZMod p)
    (hd : D % 2 = 0)
    (hfree : ∀ k, 0 < k → k < J →
      ¬ p ∣ (Nat.fib (k*D)).gcd (Nat.fib (k*D+1)-1)) :
    ((Finset.range J).filter (fun i => (Nat.fib (s+i*D) : ZMod p) = bad)).card ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  apply A154258.Lifting.fiber_card_le_two (Finset.range J) (fun i => s+i*D) bad
  · intro i _ j _
    simp [Nat.add_mod, Nat.mul_mod, hd]
  · have unequal (i j : ℕ) (hij : i < j) (hj : j < J)
        (he : ((Nat.fib (s+i*D) : ZMod p), (Nat.fib (s+i*D+1) : ZMod p)) =
          ((Nat.fib (s+j*D) : ZMod p), (Nat.fib (s+j*D+1) : ZMod p))) : False := by
      have hstep : s+i*D+(j-i)*D = s+j*D := calc
        _ = s+(i+(j-i))*D := by ring
        _ = _ := by rw [show i+(j-i)=j by omega]
      apply hfree (j-i) (by omega) (by omega)
      apply return_dvd_gcd p (s+i*D) ((j-i)*D)
      · rw [hstep]; exact (congrArg Prod.fst he).symm
      · rw [hstep]; exact (congrArg Prod.snd he).symm
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (unequal i j h (Finset.mem_range.mp hj) he).elim
    · exact h
    · exact (unequal j i h (Finset.mem_range.mp hi) he.symm).elim

private theorem six_gcd_free (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h19 : p ≠ 19) (k : ℕ) (hk : 0 < k) (hk' : k < 5) :
    ¬ p ∣ (Nat.fib (k*6)).gcd (Nat.fib (k*6+1)-1) := by
  intro divides
  have h : (Nat.fib (k*6)).gcd (Nat.fib (k*6+1)-1) ∣ 2*2*2*2*3*3*19 := by
    interval_cases k <;> decide
  have hbad := dvd_trans divides h
  simp only [hp.dvd_mul] at hbad
  have a := mt (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2
  have b := mt (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
  have c := mt (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp h19
  rcases hbad with ((((((h|h)|h)|h)|h)|h)|h) <;> first | exact a h | exact b h | exact c h

/-- Every pair of prime residue conditions outside the three exceptional
state-return primes has a common survivor in the five stride-six positions. -/
theorem two_six_escape (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp19 : p ≠ 19)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq19 : q ≠ 19)
    (s : ℕ) (a : ZMod p) (b : ZMod q) :
    ∃ i < 5, (Nat.fib (s+i*6) : ZMod p) ≠ a ∧ (Nat.fib (s+i*6) : ZMod q) ≠ b := by
  let A := (Finset.range 5).filter (fun i => (Nat.fib (s+i*6) : ZMod p) = a)
  let B := (Finset.range 5).filter (fun i => (Nat.fib (s+i*6) : ZMod q) = b)
  have hA : A.card ≤ 2 := short_fiber_by_gcd p hp s 6 5 a (by decide) (six_gcd_free p hp hp2 hp3 hp19)
  have hB : B.card ≤ 2 := short_fiber_by_gcd q hq s 6 5 b (by decide) (six_gcd_free q hq hq2 hq3 hq19)
  have hsmall : (A ∪ B).card < (Finset.range 5).card := by
    have h := Finset.card_union_le A B
    rw [Finset.card_range]
    omega
  obtain ⟨i,hi,h⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  exact ⟨i,Finset.mem_range.mp hi,
    fun hx => h (Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hi,hx⟩)),
    fun hy => h (Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hi,hy⟩))⟩

end A154258.Strides

#print axioms A154258.Strides.return_dvd_gcd
#print axioms A154258.Strides.short_fiber_by_gcd
#print axioms A154258.Strides.two_six_escape
