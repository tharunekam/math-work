import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace Rule30WindowCharging

/-- Nonconsecutive marked times each looking forward fewer than 2h steps
can charge at most h marks to a single observed event. -/
theorem separated_forward (marks events : Finset Nat) (h : Nat)
    (cover : ∀ t∈marks, ∃ s∈events, t≤s ∧ s<t+2*h)
    (separate : ∀ t∈marks, t+1∉marks) : marks.card≤h*events.card := by
  classical
  let next := fun t => if ht : t∈marks then Classical.choose (cover t ht) else 0
  have good (t : Nat) (ht : t∈marks) :
      next t∈events ∧ t≤next t ∧ next t<t+2*h := by
    dsimp only [next]
    rw [dif_pos ht]
    exact Classical.choose_spec (cover t ht)
  let f := fun t : Nat => ((next t-t)/2,next t)
  have bound : marks.card≤((Finset.range h).product events).card := by
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      have w:=good t ht
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [f]; omega),w.1⟩
    · intro a ha b hb eq
      have same : next a=next b := congrArg Prod.snd eq
      have close : (next a-a)/2=(next b-b)/2 := congrArg Prod.fst eq
      have p:=good a ha
      have q:=good b hb
      by_cases ab : a+1=b
      · exact False.elim ((separate a ha) (ab.symm ▸ hb))
      by_cases ba : b+1=a
      · exact False.elim ((separate b hb) (ba.symm ▸ ha))
      omega
  simpa only [Finset.card_product,Finset.card_range] using bound

end Rule30WindowCharging
#print axioms Rule30WindowCharging.separated_forward
