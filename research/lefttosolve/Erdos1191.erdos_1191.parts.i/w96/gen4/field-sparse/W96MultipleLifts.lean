import W96FieldPairs

/-! A field coordinate may have several integer lifts. Recovering two labels
from a sum then reduces uniqueness to sums and differences inside each fiber. -/

namespace W96MultipleLifts

def fiber {K : Type*} (S : Set ℕ) (label : ℕ → K) (k : K) : Set ℕ :=
  {x | x ∈ S ∧ label x = k}

/-- The complete integer-lift criterion when an integer sum determines the
unordered pair of labels. This includes any number of extra lifts. -/
theorem sidon_iff_fibers {K : Type*} (S : Set ℕ) (label : ℕ → K)
    (recover : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + c = b + d →
      (label a = label b ∧ label c = label d) ∨ (label a = label d ∧ label c = label b)) :
    IsSidon S ↔
      (∀ k, IsSidon (fiber S label k)) ∧
      (∀ k l, k ≠ l → ∀ a ∈ fiber S label k, ∀ b ∈ fiber S label k,
        ∀ c ∈ fiber S label l, ∀ d ∈ fiber S label l, a < b → c < d → b - a ≠ d - c) := by
  constructor
  · intro all
    constructor
    · intro k a ha b hb c hc d hd eqn
      exact all a ha.1 b hb.1 c hc.1 d hd.1 eqn
    · intro k l distinct a ha b hb c hc d hd ab cd eqn
      have sums : b + c = a + d := by omega
      rcases all b hb.1 a ha.1 c hc.1 d hd.1 sums with ⟨ba, _⟩ | pair
      · omega
      · exact distinct (hb.2.symm.trans ((congrArg label pair.1).trans hd.2))
  · rintro ⟨within, disjoint⟩
    have aligned {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
        (eqn : a + c = b + d) (first : label a = label b) (second : label c = label d) :
        (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
      by_cases same : label a = label c
      · exact within (label a) a ⟨ha, rfl⟩ b ⟨hb, first.symm⟩ c ⟨hc, same.symm⟩
          d ⟨hd, second.symm.trans same.symm⟩ eqn
      · have noGap := disjoint (label a) (label c) same
        by_cases ab : a = b
        · exact Or.inl ⟨ab, by omega⟩
        · rcases lt_or_gt_of_ne ab with ab | ba
          · exact (noGap a ⟨ha, rfl⟩ b ⟨hb, first.symm⟩ d ⟨hd, second.symm⟩ c ⟨hc, rfl⟩
              ab (by omega) (by omega)).elim
          · exact (noGap b ⟨hb, first.symm⟩ a ⟨ha, rfl⟩ c ⟨hc, rfl⟩ d ⟨hd, second.symm⟩
              ba (by omega) (by omega)).elim
    intro a ha b hb c hc d hd eqn
    rcases recover a ha b hb c hc d hd eqn with ⟨ab, cd⟩ | ⟨ad, cb⟩
    · exact aligned ha hb hc hd eqn ab cd
    · rcases aligned ha hd hc hb (by omega) ad cb with same | same
      · exact Or.inr same
      · exact Or.inl same

/-- The product/sum interface supplies unordered-label recovery without an
injectivity assumption on the lift table. -/
theorem recover_of_decoders {K : Type*} [Field K] (S : Set ℕ) (label sumCode productCode : ℕ → K)
    (sums : ∀ x ∈ S, ∀ y ∈ S, sumCode (x + y) = label x + label y)
    (products : ∀ x ∈ S, ∀ y ∈ S, productCode (x + y) = label x * label y) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + c = b + d →
      (label a = label b ∧ label c = label d) ∨ (label a = label d ∧ label c = label b) := by
  intro a ha b hb c hc d hd equal
  exact W96FieldPairs.pair_of_sum_product
    ((sums a ha c hc).symm.trans ((congrArg sumCode equal).trans (sums b hb d hd)))
    ((products a ha c hc).symm.trans ((congrArg productCode equal).trans (products b hb d hd)))

end W96MultipleLifts
