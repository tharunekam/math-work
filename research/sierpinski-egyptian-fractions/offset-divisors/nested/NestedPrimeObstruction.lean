import NestedArithmetic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

/-! An unbounded lower bound for the search parameters of exact nested
certificates on arbitrarily large primes in any progression 1 mod D. -/
namespace Sierpinski.NestedPrimeObstruction
open NestedArithmetic

private theorem transfer {m a b : ℕ} (h : a≡b [MOD m]) (hd : m∣a) : m∣b :=
  Nat.dvd_of_mod_eq_zero (h.symm.trans (Nat.mod_eq_zero_of_dvd hd))

/-- The actual divisor cannot be uniformly small at primes near 1 in every
bounded congruence. -/
theorem direct_impossible {p s d : ℕ} (one : p≡1 [MOD 5*s*d])
    (hw : witness p s d) : False := by
  obtain ⟨hs,_,hf,hr⟩ := hw
  have pd : p≡1 [MOD d] := Nat.ModEq.of_dvd (Nat.dvd_mul_left d _) one
  have pm : p≡1 [MOD 5*s] := Nat.ModEq.of_dvd (Nat.dvd_mul_right (5*s) _) one
  have eq1 : s*p+1≡s+1 [MOD d] := by
    simpa only [Nat.mul_one] using (Nat.ModEq.mul_left s pd).add_right 1
  have hd : d≤s+1 := Nat.le_of_dvd (by omega) (transfer eq1 hf)
  have hsum : 5*s∣d+1 := by
    rcases hr with h | h
    · exact h
    · simpa only [Nat.add_comm 1 d] using transfer (pm.add_right d) h
  have hm := Nat.le_of_dvd (show 0<d+1 by omega) hsum
  omega

/-- Neither affine progression captures 1 modulo 5st at positive s,t. -/
theorem complementary_impossible {p s t : ℕ} (hs : 0<s) (ht : 0<t)
    (one : p≡1 [MOD 5*s*t]) (hl : isLinear p s t) : False := by
  have hd : 5*s*t∣s+t+1 := by
    rcases hl with ha | hb
    · apply transfer _ ha
      simpa only [Nat.mul_one] using ((Nat.ModEq.mul_left s one).add_right t).add_right 1
    · apply transfer _ hb
      simpa only [Nat.mul_one] using (Nat.ModEq.mul_left (s+t) one).add_right 1
  have hle := Nat.le_of_dvd (show 0<s+t+1 by omega) hd
  have hst : s≤s*t := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left s (show 1≤t by omega)
  have hts : t≤s*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (show 1≤s by omega)
  rw [Nat.mul_assoc] at hle
  omega

/-- In every prescribed progression 1 mod D there are arbitrarily large
primes at which both sides of every factorization behind a nested witness
require parameter product greater than B. -/
theorem prime_forces_both_large (D B cutoff : ℕ) (hD : 0<D) :
    ∃ p : ℕ, p.Prime ∧ cutoff<p ∧ p≡1 [MOD D] ∧
      ∀ s d : ℕ, witness p s d → B<s*d ∧
        ∀ t : ℕ, t*d=s*p+1 → B<s*t := by
  let L := D*(5*B.factorial)
  have hL : 0<L := Nat.mul_pos hD (Nat.mul_pos (by decide) (Nat.factorial_pos B))
  obtain ⟨p,prime,large,one⟩ := Nat.exists_prime_gt_modEq_one cutoff hL.ne'
  refine ⟨p,prime,large,Nat.ModEq.of_dvd (Nat.dvd_mul_right D _) one,?_⟩
  intro s d hw
  have modsmall (s a : ℕ) (hs : 0<s) (ha : 0<a) (small : s*a≤B) :
      p≡1 [MOD 5*s*a] := by
    have hf := Nat.dvd_factorial (Nat.mul_pos hs ha) small
    have hm : 5*s*a∣5*B.factorial := by
      simpa only [Nat.mul_assoc] using Nat.mul_dvd_mul_left 5 hf
    exact Nat.ModEq.of_dvd (Nat.dvd_trans hm (Nat.dvd_mul_left _ D)) one
  constructor
  · by_contra! h
    exact direct_impossible (modsmall s d hw.1 hw.2.1 h) hw
  · intro t he
    obtain ⟨u,hu,huEq,hl⟩ := to_linear hw
    have same : u=t := Nat.eq_of_mul_eq_mul_right hw.2.1 (huEq.trans he.symm)
    subst t
    by_contra! h
    exact complementary_impossible hw.1 hu (modsmall s u hw.1 hu h) hl

end Sierpinski.NestedPrimeObstruction
