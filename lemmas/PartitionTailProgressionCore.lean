module
prelude

public import Init.Tactics
public import Init.RCases
public import Init.NotationExtra
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section

namespace PartitionTailProgression

/-- A witness up to n is equivalent to a member of the negative-one residue
class strictly below n times the modulus. The predicate may be primality or any
other predicate that excludes zero. This version also covers zero modulus. -/
theorem bounded_iff (P : Nat → Prop) (hzero : ¬ P 0) (n m : Nat) :
    (∃ k : Nat, 0 < k ∧ k ≤ n ∧ P (k * m - 1)) ↔
      ∃ p : Nat, P p ∧ p < n * m ∧ m ∣ p + 1 := by
  constructor
  · rintro ⟨k, hk, hkn, hP⟩
    have hm : 0 < m := by
      cases m with
      | zero => exact False.elim (hzero (by simpa using hP))
      | succ t => exact Nat.zero_lt_succ t
    have hpos : 0 < k * m := Nat.mul_pos hk hm
    have hbound : k * m ≤ n * m := Nat.mul_le_mul_right _ hkn
    refine ⟨k * m - 1, hP, by omega, k, ?_⟩
    rw [Nat.mul_comm m k]
    omega
  · rintro ⟨p, hP, hlt, k, hk⟩
    have hm : 0 < m := by
      cases m with
      | zero => simp at hlt
      | succ t => exact Nat.zero_lt_succ t
    have hkm : k * m = p + 1 := (Nat.mul_comm _ _).trans hk.symm
    have hkpos : 0 < k := by
      cases k with
      | zero => simp at hkm
      | succ t => exact Nat.zero_lt_succ t
    have hle : k ≤ n := by
      exact if h : k ≤ n then h else by
        have hlt' : n * m < k * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
        omega
    exact ⟨k, hkpos, hle, by simpa [hkm] using hP⟩

/-- Once a first prime in the progression is known, the finite witness bound
is exactly the upper bound on that first prime. -/
theorem first_iff (P : Nat → Prop) (hzero : ¬ P 0) (n m first : Nat)
    (hP : P first) (hd : m ∣ first + 1)
    (hfirst : ∀ p : Nat, P p → m ∣ p + 1 → first ≤ p) :
    (∃ k : Nat, 0 < k ∧ k ≤ n ∧ P (k * m - 1)) ↔ first < n * m := by
  rw [bounded_iff P hzero n m]
  constructor
  · rintro ⟨p, hp, hlt, hdiv⟩
    exact Nat.lt_of_le_of_lt (hfirst p hp hdiv) hlt
  · intro h
    exact ⟨first, hP, h, hd⟩

#print axioms bounded_iff
#print axioms first_iff

end PartitionTailProgression
