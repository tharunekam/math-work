prelude
import Init.Data.List.Lemmas
import Init.Omega

namespace A154258.RatioChain

def ending (left : Nat) : List Nat → Nat
  | [] => left
  | right::tail => ending right tail

def smallEdges (left : Nat) : List Nat → Prop
  | [] => True
  | right::tail => 6*right ≤ 7*left ∧ smallEdges right tail

/-- If an interleaving chain has adjacent ratios at most seven sixths,
any actual consecutive pair enclosed by the chain has the same bound. -/
theorem enclosure (s : Nat → Prop) (a b : Nat) (hab : a < b)
    (consecutive : ∀ z, s z → z ≤ a ∨ b ≤ z) (xs : List Nat) (left : Nat)
    (members : ∀ z ∈ xs, s z) (low : left ≤ a) (high : b ≤ ending left xs)
    (small : smallEdges left xs) : 6*b ≤ 7*a := by
  induction xs generalizing left with
  | nil =>
    change b ≤ left at high
    omega
  | cons z zs ih =>
    obtain ⟨first, rest⟩ := small
    by_cases h : b ≤ z
    · omega
    · have hz : z ≤ a := (consecutive z (members z List.mem_cons_self)).resolve_right h
      exact ih z (fun u hu => members u (List.mem_cons_of_mem _ hu)) hz high rest

#print axioms enclosure

end A154258.RatioChain
