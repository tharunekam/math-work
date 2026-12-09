import FiniteInitialPresentation
import CofinalOrdinalSum

/-! Positive partition relations for finite sums of infinite initial ordinals and cofinal tails. -/

namespace OrdinalRay

open Cardinal Ordinal
open scoped Cardinal

/-- Every graph on a finite ordinal sum of arbitrary infinite initial
ordinals has a ray or an independent set of the entire prescribed order type. -/
theorem at_finite_ordered_sum_of_infinite_initial_ordinals (ks : List Cardinal.{0})
    (inf : ∀ k ∈ ks, ℵ₀ ≤ k) :
    Erdos601.HasPathOrIndepSetOfType (ks.foldr (fun k α => k.ord + α) 0) := by
  obtain ⟨X,r,w,val,⟨m⟩⟩ := list_of_initial_ordinals_has_presentation ks inf
  let : IsWellOrder X r := w
  exact val ▸ at_finite_initial_presentation m

/-- A finite initial-ordinal prefix can precede a countable tail of blocks of
unbounded cardinality below κ. Earlier prefix blocks may be larger than κ. -/
theorem at_finite_initial_prefix_and_cofinal_tail
    (ks : List Cardinal.{0}) (prefixInf : ∀ k ∈ ks, ℵ₀ ≤ k)
    (κ : Cardinal.{0}) (infinite : ℵ₀ ≤ κ) (f : ℕ → Ordinal.{0})
    (below : ∀ n, (f n).card < κ) (cofinal : ∀ c < κ, ∃ n, c < (f n).card) :
    Erdos601.HasPathOrIndepSetOfType
      (ks.foldr (fun k a => k.ord + a) (⨆ n, ordinal_prefix_sum f n)) := by
  rw [countable_sum_of_cofinal_cardinals κ infinite f below cofinal]
  have good : ∀ k ∈ ks ++ [κ], ℵ₀ ≤ k := by
    intro k hk
    rcases List.mem_append.mp hk with member | last
    · exact prefixInf k member
    · obtain rfl := List.mem_singleton.mp last
      exact infinite
  simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil, add_zero] using
    at_finite_ordered_sum_of_infinite_initial_ordinals (ks ++ [κ]) good

end OrdinalRay

#print axioms OrdinalRay.at_finite_ordered_sum_of_infinite_initial_ordinals
#print axioms OrdinalRay.at_finite_initial_prefix_and_cofinal_tail
