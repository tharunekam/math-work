import Support26407SieveCompositeFermat

namespace Support26407SieveComposite

open Repeated41TailRows (PrimeDivisors)

/-- Trial divisors in the published 26407 search, in search order. -/
def small : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 67, 71, 73, 79, 83, 89, 97]

def bases : List Nat := [2,3,5]

/-- Square-and-multiply modular power. This form uses the bit length of the
exponent as structural fuel, so prime-tested indices can be very large. -/
def residue (base modulus : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % modulus
  | k+1, e =>
    let half := residue base modulus k (e/2)
    let square := half*half%modulus
    if e%2=0 then square else square*base%modulus

private theorem residue_eq (b n k e : Nat) (bound : e < 2^k) :
    residue b n k e = b^e%n := by
  induction k generalizing e with
  | zero =>
    have z : e=0 := by simpa using Nat.le_of_lt_succ bound
    simp [z,residue]
  | succ k ih =>
    have half : e/2 < 2^k := Nat.div_lt_of_lt_mul (by
      simpa [Nat.pow_succ,Nat.mul_comm] using bound)
    have square : (b^(e/2)%n * (b^(e/2)%n))%n = b^((e/2)*2)%n := by
      rw [Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.pow_mul,Nat.pow_two]
    simp only [residue,ih _ half,square]
    split
    next heven =>
      have eq : e/2*2=e := by omega
      rw [eq]
    next hodd =>
      have eq : (e/2*2).succ=e := by omega
      rw [Nat.mod_mul_mod,← Nat.pow_succ,eq]

def powMod (b e n : Nat) := residue b n (e.log2+1) e

theorem powMod_eq (b e n : Nat) : powMod b e n = b^e%n :=
  residue_eq b n (e.log2+1) e Nat.lt_log2_self

/-- The search rejects a smaller trial divisor, or a failing Fermat test.
On positive moduli the three-argument Python power is modular power. -/
def certifiedComposite (n : Nat) : Bool :=
  small.any (fun d => decide (d<n ∧ n%d=0)) ||
  bases.any (fun b => decide (powMod b (n-1) n ≠ 1))

theorem certifiedComposite_iff (n : Nat) : certifiedComposite n = true ↔
    (∃ d ∈ small, d<n ∧ n%d=0) ∨ (∃ b ∈ bases, b^(n-1)%n ≠ 1) := by
  simp only [certifiedComposite,Bool.or_eq_true_iff,List.any_eq_true,decide_eq_true_eq,powMod_eq]

/-- For the actual search all ordinary primes exceed 18128, hence every
tested base is positive and smaller than the prime. -/
theorem prime_survives {n : Nat} (prime : PrimeDivisors n) (large : 5<n) :
    certifiedComposite n = false := by
  apply Bool.eq_false_iff.mpr
  intro reject
  rcases (certifiedComposite_iff n).mp reject with ⟨d,hm,lt,dv⟩ | ⟨b,hm,bad⟩
  · have positive : ∀ x ∈ small, 1<x := by decide +kernel
    have nontriv := positive d hm
    rcases prime.2 d (Nat.dvd_of_mod_eq_zero dv) with eq | eq <;> omega
  · have limits : ∀ x ∈ bases, 0<x ∧ x≤5 := by decide +kernel
    obtain ⟨pos,upper⟩ := limits b hm
    exact bad (Support26407SieveCompositeFermat.fermat prime pos (Nat.lt_of_le_of_lt upper large))

theorem rejects_nonprime {n : Nat} (large : 5<n) (reject : certifiedComposite n=true) :
    ¬ PrimeDivisors n := by
  intro prime
  rw [prime_survives prime large] at reject
  contradiction

#print axioms powMod_eq
#print axioms certifiedComposite_iff
#print axioms prime_survives
#print axioms rejects_nonprime
end Support26407SieveComposite
