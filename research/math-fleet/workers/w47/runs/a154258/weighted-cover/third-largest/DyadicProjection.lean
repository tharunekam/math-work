prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Data.Int.Pow
import Init.Omega
import Init.RCases

namespace A154258.PeriodBound

/-- In a nonempty projected list the last weight is one. For each earlier
position, preserving its prefix bounds its weight by b times its suffix sum. -/
def Projected (b : Nat) : List Nat → Prop
  | [] => True
  | x::xs => (xs = [] → x = 1) ∧ (xs ≠ [] → x ≤ b*xs.sum) ∧ Projected b xs

private theorem dyadic_gap {e n : Nat} (h : 2^e < 2^(n+1)) : 2^e ≤ 2^n := by
  by_cases le : e ≤ n
  · exact Nat.pow_le_pow_right (by decide) le
  · have hne : n+1 ≤ e := by omega
    exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hne)) h)

/-- A projected list of powers of two has at most the geometric binary tail
sum. This uses the arithmetic gap between consecutive powers of two. -/
theorem dyadic_sum (xs : List Nat) (hp : Projected 2 xs)
    (powers : ∀ x ∈ xs, ∃ e : Nat, x = 2^e) : xs.sum < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨last, quota, rest⟩ := hp
    have bound := ih rest (fun t ht => powers t (by simp [ht]))
    by_cases empty : xs = []
    · subst xs
      simp [last rfl]
    · obtain ⟨e, hxe⟩ := powers x (by simp)
      have upper := quota empty
      have hsmall : 2^e < 2^(xs.length+1) := by
        rw [Nat.pow_succ]
        omega
      have hx := dyadic_gap hsmall
      change x + xs.sum < 2^(xs.length+1)
      rw [Nat.pow_succ]
      omega

/-- In particular the largest two-adic order of the original periods is at most
their number, whenever their projected full-fiber and prefix inequalities hold. -/
theorem dyadic_depth {E : Nat} (xs : List Nat) (hp : Projected 2 xs)
    (powers : ∀ x ∈ xs, ∃ e : Nat, x = 2^e) (initial : 2^E ≤ 2*xs.sum) :
    E ≤ xs.length := by
  have bound := dyadic_sum xs hp powers
  have hstrict : 2^E < 2^(xs.length+1) := by
    rw [Nat.pow_succ]
    omega
  by_cases ok : E ≤ xs.length
  · exact ok
  · have higher := Nat.pow_le_pow_right (n:=2) (by decide) (show xs.length+1 ≤ E by omega)
    exact False.elim ((Nat.not_lt_of_ge higher) hstrict)

#print axioms dyadic_sum
#print axioms dyadic_depth

end A154258.PeriodBound
