import SpanBounds

namespace FourTermInterval.Endpoint

/-- Every admissible selection in the zero-based interval has at most b elements. -/
def Upper (n b : Nat) : Prop :=
  ∀ chosen : Nat → Bool, Free chosen n → count chosen 0 n ≤ b

theorem count_snoc (s : Nat → Bool) (i n : Nat) :
    count s i (n+1) = count s i n + (if s (i+n) then 1 else 0) := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    change (if s i then 1 else 0) + count s (i+1) (n+1) =
      ((if s i then 1 else 0) + count s (i+1) n) + (if s (i+(n+1)) then 1 else 0)
    rw [ih]
    have e : i+1+n=i+(n+1) := by omega
    rw [e, Nat.add_assoc]

private theorem prefix_free {s : Nat → Bool} {n : Nat} (h : Free s (n+1)) : Free s n := by
  intro a d hd hlen
  exact h a d hd (by omega)

/-- Deletion of the right endpoint increases a previous upper bound by at most one. -/
theorem deletion {n b : Nat} (prev : Upper n b) : Upper (n+1) (b+1) := by
  intro s h
  have small := prev s (prefix_free h)
  rw [count_snoc]
  split <;> omega

/-- If a selection exceeds the previous bound it contains both endpoints.
This reduces a plateau step to assignments with two fixed bits. -/
theorem endpoints_of_excess {s : Nat → Bool} {n b : Nat} (prev : Upper n b)
    (free : Free s (n+1)) (excess : b < count s 0 (n+1)) : s 0 = true ∧ s n = true := by
  have hp := prev s (prefix_free free)
  have hf : Free (fun j => s (1+j)) n := free_translate free (by omega)
  have hs := prev (fun j => s (1+j)) hf
  rw [count_translate, Nat.add_zero] at hs
  constructor
  · cases e : s 0 with
    | true => rfl
    | false => simp [count, e] at excess; omega
  · cases e : s n with
    | true => rfl
    | false => rw [count_snoc] at excess; simp [e] at excess; omega

/-- A verified bound on endpoint-containing selections suffices for the full plateau. -/
theorem plateau {n b : Nat} (prev : Upper n b)
    (check : ∀ s : Nat → Bool, Free s (n+1) → s 0 = true → s n = true →
      count s 0 (n+1) ≤ b) : Upper (n+1) b := by
  intro s h
  by_cases small : count s 0 (n+1) ≤ b
  · exact small
  · have ends := endpoints_of_excess prev h (by omega)
    exact check s h ends.1 ends.2

#print axioms deletion
#print axioms endpoints_of_excess
#print axioms plateau

end FourTermInterval.Endpoint
