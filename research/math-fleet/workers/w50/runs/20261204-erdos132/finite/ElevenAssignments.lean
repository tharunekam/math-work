import ElevenTemplateBudget

namespace Erdos132.ElevenTemplateBudget

abbrev Assignment := List (Counts × Nat)

def receiving (xs : Assignment) (k : Nat) := (xs.filter (fun p => p.2 == k)).length

def assigned (xs : Assignment) : Counts :=
  ⟨receiving xs 0, receiving xs 1, receiving xs 2, receiving xs 3, receiving xs 4⟩

theorem entry_assigned (xs : Assignment) (k : Nat) (hk : k ∈ colors) :
    entry (assigned xs) k = receiving xs k := by
  simp [colors] at hk
  rcases hk with h | h | h | h | h <;> subst k <;> rfl

theorem total_assigned (xs : Assignment) (valid : ∀ p ∈ xs, p.2 ∈ colors) :
    total (assigned xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have h := valid p (by simp)
    have tail := ih (fun q hq => valid q (List.mem_cons_of_mem p hq))
    simp [colors] at h
    simp only [assigned, total] at tail ⊢
    rcases h with h | h | h | h | h <;>
      simp [receiving, h] at tail ⊢ <;> omega

/-- All listed ten-site distance words have one of these 14 pairs of minimum
and maximum multiplicities, regardless of how their five colours are named. -/
theorem allowed_model (m : Model) (hm : m ∈ models) : extremes m.base ∈ allowed := by
  have all : models.all (fun m => allowed.contains (extremes m.base)) = true := by decide
  simpa using List.all_eq_true.mp all m hm

/-- Each old vertex carries the colour of its edge to the eleventh site. Its
removal leaves a ten-site card whose two extreme multiplicities identify one
of the permitted pairs. These data alone rule out a single rare colour. -/
theorem two_rare_of_cards (m : Model) (hm : m ∈ models) (xs : Assignment)
    (ten : xs.length = 10) (rows : m.rows = xs.map Prod.fst)
    (valid : ∀ p ∈ xs, p.2 ∈ colors)
    (cards : ∀ p ∈ xs, ∃ card ∈ models,
      extremes (deleted (add m.base (assigned xs)) p.1 p.2) = extremes card.base) :
    2 ≤ rareCount (add m.base (assigned xs)) := by
  apply two_rare_of_assignment m hm (assigned xs) ((total_assigned xs valid).trans ten) xs rows valid
  · exact entry_assigned xs
  · intro p hp
    obtain ⟨card,member,eq⟩ := cards p hp
    rw [eq]
    exact allowed_model card member

end Erdos132.ElevenTemplateBudget
#print axioms Erdos132.ElevenTemplateBudget.entry_assigned
#print axioms Erdos132.ElevenTemplateBudget.total_assigned
#print axioms Erdos132.ElevenTemplateBudget.allowed_model
#print axioms Erdos132.ElevenTemplateBudget.two_rare_of_cards
