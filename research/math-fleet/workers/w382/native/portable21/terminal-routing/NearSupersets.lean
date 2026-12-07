import Std

namespace Erdos142Interval90.NearSupersets

/-- Check every near word between the required sites and the available sites. -/
def visit (required available : Nat) (test : Nat → Bool) : Nat → Nat → Bool
  | 0, base => test base
  | n+1, base =>
    (required.testBit n || visit required available test n base) &&
    (!available.testBit n || visit required available test n (base+2^n))

theorem visit_sound (required available : Nat) (test : Nat → Bool) (n base word : Nat)
    (short : word < 2^n)
    (lower : ∀ j < n, required.testBit j = true → word.testBit j = true)
    (upper : ∀ j < n, word.testBit j = true → available.testBit j = true)
    (all : visit required available test n base = true) : test (base+word) = true := by
  induction n generalizing base word with
  | zero =>
    have h : word < 1 := by simpa using short
    have z : word = 0 := by omega
    simpa [visit,z] using all
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp all
    by_cases small : word < 2^n
    · have cold := Nat.testBit_lt_two_pow small
      have absent : required.testBit n = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        exact Bool.noConfusion ((lower n (by omega) hit).symm.trans cold)
      apply ih base word small (fun j hj => lower j (by omega)) (fun j hj => upper j (by omega))
      simpa [absent] using parts.1
    · have high := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega : 2^n ≤ word) short
      have can := upper n (by omega) high
      have less : word-2^n < 2^n := by rw [Nat.pow_succ] at short; omega
      have whole : 2^n+(word-2^n)=word := by omega
      have lowEq (j : Nat) (hj : j<n) : word.testBit j = (word-2^n).testBit j := by
        have h := Nat.testBit_two_pow_add_gt hj (word-2^n)
        rw [whole] at h
        exact h
      have out := ih (base+2^n) (word-2^n) less
        (fun j hj on => (lowEq j hj).symm.trans (lower j (by omega) on))
        (fun j hj on => upper j (by omega) ((lowEq j hj).trans on))
        (by simpa [can] using parts.2)
      simpa only [show base+2^n+(word-2^n)=base+word by omega] using out

def check (required available : Nat) (test : Nat → Bool) := visit required available test 22 0

theorem sound {required available word : Nat} {test : Nat → Bool} (short : word < 2^22)
    (lower : ∀ j < 22, required.testBit j = true → word.testBit j = true)
    (upper : ∀ j < 22, word.testBit j = true → available.testBit j = true)
    (all : check required available test = true) : test word = true := by
  simpa only [Nat.zero_add] using visit_sound required available test 22 0 word short lower upper all

#print axioms sound
end Erdos142Interval90.NearSupersets
