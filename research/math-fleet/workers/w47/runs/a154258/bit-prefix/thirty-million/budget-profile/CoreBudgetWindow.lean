module
public import TranslatedCore
import Init.RCases

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits

/-- Restrict the covered interval while retaining a previously proved primality mask. -/
theorem core_from_window {o l r width flags qs cap n : Nat}
    {rows : List (Nat × Nat × Nat)}
    (lg : 3 ≤ o) (cut : o+width < qs^2) (within : r ≤ width)
    (checks : (divisorsBelow qs).all (testPrime flags o width) = true)
    (valid : rowBudget cap rows = true) (cover : coverTest flags l r rows = true)
    (lo : o+l ≤ n) (hi : n ≤ o+r) : CoreBounded cap n := by
  have bd : l ≤ n-o ∧ n-o ≤ r := by omega
  obtain ⟨u,mem,ule,marked⟩ := witness_of_shiftedUnion (interval_bits (of_decide_eq_true cover) bd.1 bd.2)
  obtain ⟨⟨v,s,t⟩,inside,eq⟩ := List.mem_map.mp mem
  change v=u at eq
  subst v
  have row := List.all_eq_true.mp valid (u,s,t) inside
  change (Core.rowTest (u,s,t) && decide (u ≤ cap)) = true at row
  rw [Bool.and_eq_true] at row
  obtain ⟨hg,limit⟩ := row
  change decide (1<s ∧ 1<t ∧ ((Core.fibPair s).1%2=1 ∨ (Core.fibPair t).1%2=1) ∧
    (Core.fibPair s).1+(Core.fibPair t).1^2=u) = true at hg
  obtain ⟨hs,ht,par,value⟩ := of_decide_eq_true hg
  have bounded := of_decide_eq_true limit
  let p := o+(n-o-u)
  have factors : ∀ a b, a*b=p → a=1 ∨ b=1 := unit_factors lg cut (by omega) checks marked
  have pge : 3 ≤ p := by dsimp [p]; omega
  have odd : p%2=1 := by
    by_cases e : p%2=0
    · have eq2 := Nat.mod_add_div p 2
      have := factors 2 (p/2) (by omega)
      omega
    · omega
  exact ⟨p,s,t,by omega,factors,odd,hs,ht,par,by omega,by dsimp [p]; omega⟩

@[expose] def CoreRange (cap first last : Nat) : Prop :=
  ∀ n, first ≤ n → n ≤ last → CoreBounded cap n

theorem join_core_range {k a b c : Nat} (left : CoreRange k a b)
    (right : CoreRange k (b+1) c) : CoreRange k a c := by
  intro n lo hi
  by_cases h : n ≤ b
  · exact left n lo h
  · exact right n (by omega) hi

#print axioms core_from_window
#print axioms join_core_range
end A154258.SegmentedPrimeCover
