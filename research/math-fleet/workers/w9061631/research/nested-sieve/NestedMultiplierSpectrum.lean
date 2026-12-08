import NestedExactMultiplier
import Mathlib.Data.Nat.Factorization.Induction

/-! The tail of the possible least multipliers at the fixed divisor 4 is
exactly the primes in class 3 modulo 4. -/

namespace SierpinskiNestedEscape

def fourWitness (n s : ℕ) : Prop := 0<s ∧ 4 ∣ s*n+1 ∧ 5*s ∣ n+4

def leastFourWitness (n s : ℕ) : Prop :=
  fourWitness n s ∧ ∀ u : ℕ, fourWitness n u → s≤u

theorem fourWitness_iff {n s : ℕ} (base : n%20=1) :
    fourWitness n s ↔ s%4=3 ∧ s ∣ (n+4)/5 := by
  have one : n ≡ 1 [MOD 4] := by
    change n%4=1%4
    omega
  have same : s*n+1 ≡ s+1 [MOD 4] := by
    simpa only [Nat.mul_one] using (one.mul_left s).add_right 1
  have first : 4 ∣ s*n+1 ↔ 4 ∣ s+1 := by
    constructor
    · intro hit
      exact Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr hit))
    · intro hit
      exact Nat.modEq_zero_iff_dvd.mp (same.trans (Nat.modEq_zero_iff_dvd.mpr hit))
  have factor : n+4 = 5*((n+4)/5) := by omega
  have second : 5*s ∣ n+4 ↔ s ∣ (n+4)/5 := by
    calc
      5*s ∣ n+4 ↔ 5*s ∣ 5*((n+4)/5) := Iff.of_eq (congrArg (fun z => 5*s ∣ z) factor)
      _ ↔ s ∣ (n+4)/5 := mul_dvd_mul_iff_left (by decide : (5:ℕ)≠0)
  unfold fourWitness
  rw [first,second]
  constructor
  · rintro ⟨_,hit,dvd⟩
    exact ⟨by omega,dvd⟩
  · rintro ⟨res,dvd⟩
    exact ⟨by omega,by omega,dvd⟩

private theorem prime_factor_three :
    ∀ n : ℕ, n%4=3 → ∃ q : ℕ, q.Prime ∧ q%4=3 ∧ q ∣ n := by
  refine induction_on_primes ?_ ?_ ?_
  · intro impossible
    omega
  · intro impossible
    omega
  · intro p a hp ih product
    rw [Nat.mul_mod] at product
    have finite : ∀ i j : Fin 4, (i.val*j.val)%4=3 → i.val=3 ∨ j.val=3 := by
      decide +kernel
    have cases := finite ⟨p%4,Nat.mod_lt _ (by decide)⟩ ⟨a%4,Nat.mod_lt _ (by decide)⟩ product
    rcases cases with left|right
    · exact ⟨p,hp,left,dvd_mul_right _ _⟩
    · obtain ⟨q,qp,qr,qd⟩ := ih right
      exact ⟨q,qp,qr,dvd_mul_of_dvd_right qd p⟩

theorem leastFourWitness_prime {n s : ℕ} (base : n%20=1) (least : leastFourWitness n s) :
    s.Prime ∧ s%4=3 := by
  obtain ⟨valid,minimum⟩ := least
  obtain ⟨sr,sd⟩ := (fourWitness_iff base).mp valid
  obtain ⟨q,qp,qr,qd⟩ := prime_factor_three s sr
  have small := minimum q ((fourWitness_iff base).mpr ⟨qr,qd.trans sd⟩)
  have reverse := Nat.le_of_dvd valid.1 qd
  have eqn : s=q := by omega
  exact ⟨by simpa only [eqn] using qp,sr⟩

/-- Each eligible value occurs above every prescribed prime bound, and every
value occurring at all is a prime in the required class. -/
theorem leastFourWitness_spectrum {q : ℕ} (large : 127<q) (L : ℕ) :
    (∃ p : ℕ, p.Prime ∧ L<p ∧ p%278460=1 ∧
      original.all (fun z => z.2.testBit (p%z.1))=true ∧ leastFourWitness p q) ↔
      q.Prime ∧ q%4=3 := by
  constructor
  · rintro ⟨p,_,_,base,_,least⟩
    have mod20 : p%20=1 := by
      calc
        p%20 = (p%278460)%20 := (Nat.mod_mod_of_dvd p (by decide : 20∣278460)).symm
        _ = 1 := by rw [base]; decide
    exact leastFourWitness_prime mod20 least
  · rintro ⟨prime,residue⟩
    obtain ⟨p,pp,pl,pb,pm,fw,rv,least⟩ := exact_least_multipliers prime large residue L
    exact ⟨p,pp,pl,pb,pm,⟨prime.pos,fw,rv⟩,fun s h => least s h.1 h.2.1 h.2.2⟩

end SierpinskiNestedEscape
