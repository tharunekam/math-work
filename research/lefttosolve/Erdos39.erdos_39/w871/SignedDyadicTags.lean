module
prelude
public import Init.Omega
public import Init.ByCases
public import Init.RCases
public import Init.TacticsExtra
public import Init.Data.Nat.Lemmas

public section

namespace Erdos39.SignedDyadicTags

@[expose] def tag (j : Nat) : Int := if j % 2 = 0 then (j : Int) else -(j : Int)

theorem tag_injective {a b : Nat} (he : tag a = tag b) : a = b := by
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
    simp [tag, ha, hb] at he <;> omega

theorem adjacent_tag_sums_ne (s m n : Nat) (hm : m ≤ s + 1) (hn : n ≤ s) :
    tag (s + 1) + tag m ≠ tag s + tag n := by
  intro he
  by_cases hs : s % 2 = 0 <;> by_cases ht : (s + 1) % 2 = 0 <;>
    by_cases h₁ : m % 2 = 0 <;> by_cases h₂ : n % 2 = 0 <;>
    simp only [tag, hs, ht, h₁, h₂, if_true, if_false] at he <;> omega

/-- If ordinary addition pins the larger dyadic label down to consecutive
values, its alternating tag sum uniquely recovers both ordered labels. -/
theorem recover {r s m n : Nat} (hm : m ≤ r) (hn : n ≤ s)
    (hr : r ≤ s + 1) (hs : s ≤ r + 1) (he : tag r + tag m = tag s + tag n) :
    r = s ∧ m = n := by
  by_cases h : r = s
  · subst s
    have htag : tag m = tag n := by omega
    exact ⟨rfl, tag_injective htag⟩
  · by_cases hlt : r < s
    · have hnext : s = r + 1 := by omega
      subst s
      exact False.elim (adjacent_tag_sums_ne r n m hn hm he.symm)
    · have hnext : r = s + 1 := by omega
      subst r
      exact False.elim (adjacent_tag_sums_ne s m n hm hn he)

end Erdos39.SignedDyadicTags
