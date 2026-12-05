prelude
import CollisionBoundary
import Init.Data.Nat.Lemmas

namespace A154258.CollisionParity

open A154258.CollisionFacts A154258.CollisionClassification A154258.CollisionBoundary

theorem square_parity (n : Nat) : sq n%2=fib n%2 := by
  unfold sq
  rw [Nat.mul_mod]
  have z : fib n%2=0 ∨ fib n%2=1 := by omega
  rcases z with z|z <;> rw [z] <;> decide

theorem shift_parity (s t : Nat) :
    shift s t%2=(fib s%2+fib t%2)%2 := by
  unfold shift
  rw [Nat.add_mod,square_parity]

theorem even_iff (n : Nat) : fib n%2=0 ↔ n%3=0 := by
  have h := odd_iff n
  omega

theorem even_shift_iff (s t : Nat) :
    shift s t%2=0 ↔ (s%3=0 ↔ t%3=0) := by
  rw [shift_parity]
  have a := even_iff s
  have b := even_iff t
  omega

theorem large_a {s t b u : Nat} (hs : s+1=2*t) (hb : b=2*t) (hu : u+2=t) :
    (admissible s t ∧ admissible b u) ∧ (shift s t%2=0 ↔ t%3=1) := by
  rw [good_iff,good_iff,even_shift_iff]
  omega

theorem large_b {s t b u : Nat} (hs : s+3=2*t) (hb : b+1=2*t) (hu : u+2=t) :
    ((admissible s t ∧ admissible b u) ↔ t%3=1) ∧ (t%3=1 → shift s t%2=0) := by
  rw [good_iff,good_iff,even_shift_iff]
  omega

#print axioms large_a
#print axioms large_b
end A154258.CollisionParity
