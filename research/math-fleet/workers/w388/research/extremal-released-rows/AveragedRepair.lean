prelude
import TightPhases

namespace ExtremalRepacking

private theorem small_cost {α : Type} (choices : List α) (cost : α → Nat) (r : Nat)
    (bound : (choices.map cost).sum < choices.length * (r+1)) :
    ∃ f ∈ choices, cost f ≤ r := by
  classical
  induction choices with
  | nil => simp at bound
  | cons f fs ih =>
    cases Classical.em (cost f ≤ r) with
    | inl good => exact ⟨f, List.mem_cons_self, good⟩
    | inr high =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at bound
      obtain ⟨g,hg,ok⟩ := ih (by omega)
      exact ⟨g,List.mem_cons_of_mem _ hg,ok⟩

/-- Average the number of holes of explicitly listed tight-family assignments in an
    extension. The new moduli are all distinct and lie outside the old cutoff. -/
theorem extension_of_total_holes {A B : Nat → Prop} {H m L : Nat} (T : TightFamily A H m)
    (choices : List (Fin m → Fin m)) (onto : ∀ f ∈ choices, ∀ j, ∃ i, f i = j)
    (holes : (Fin m → Fin m) → List Nat) (newRows : List Nat)
    (distinct : newRows.Nodup) (fresh : ∀ p ∈ newRows, ¬ A p)
    (old_valid : ∀ p, A p → B p) (new_valid : ∀ p ∈ newRows, B p)
    (arm : ∀ f ∈ choices, ∀ n, H < n → n ≤ H+L →
      (∃ p, A p ∧ n % p = T.assign (T.site ∘ f) p % p) ∨ n ∈ holes f)
    (budget : (choices.map (fun f => (holes f).length)).sum <
      choices.length * (newRows.length+1)) : Covers B (H+L) := by
  obtain ⟨f,hf,cheap⟩ := small_cost choices (fun f => (holes f).length) newRows.length budget
  apply cover_of_groups (T.assign (T.site ∘ f)) [] newRows (holes f) (by simp) distinct
    (by simp) (by simpa using new_valid) _ cheap
  intro n lo hi
  have old : (∃ p, A p ∧ n % p = T.assign (T.site ∘ f) p % p) →
      FixedHit B (T.assign (T.site ∘ f)) ([].map Group.row ++ newRows) n := by
    rintro ⟨p,allowed,hit⟩
    exact ⟨p,old_valid p allowed,by simpa using (fun h => fresh p h allowed),hit⟩
  cases Classical.em (n ≤ H) with
  | inl inside => exact Or.inl (old (T.permuted_cover f (onto f hf) n lo inside))
  | inr beyond =>
    cases arm f hf n (by omega) hi with
    | inl hit => exact Or.inl (old hit)
    | inr missed => exact Or.inr (Or.inl missed)

end ExtremalRepacking
#print axioms ExtremalRepacking.extension_of_total_holes
