import E19CensusAdvance

namespace E19CensusInduction
open E19Unordered E19AutomaticExtension E19LayerWitness E19CensusAdvance

/-- A family grows in nondecreasing order of line size. Its restrictions are
exactly pairwise linearity, the size window and the loss budget for twelve
usable vertices. The newest row is stored at the head. -/
inductive Legal : List Nat → Prop where
  | empty : Legal []
  | extend {rows : List Nat} {m : Nat} (previous : Legal rows) (bound : m < 2^12)
      (linear : ∀ r ∈ rows, ∀ x y, m.testBit x = true → m.testBit y = true →
        r.testBit x = true → r.testBit y = true → x = y)
      (lower : minimum rows ≤ (points m).length) (upper : (points m).length < 6)
      (budget : loss rows + ((points m).length * ((points m).length - 1) / 2 - 1) ≤ 23) :
      Legal (m :: rows)

theorem Legal.bounds {rows : List Nat} (legal : Legal rows) : ∀ m ∈ rows, m < 2^12 := by
  induction legal with
  | empty => simp
  | extend _ bound _ _ _ _ ih =>
    intro m member
    rcases List.mem_cons.mp member with eq | existing
    · rw [eq]; exact bound
    · exact ih m existing

private theorem empty_iso : Equivalent 12 [] [] := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,?_,?_⟩ <;> simp

/-- If every model in each certified layer has a checked table, the census
contains an isomorphic representative of every legal original family up to
the last covered depth. Hypotheses concern only finite tables and the input
geometry, with no assumptions about the canonicalizer. -/
theorem represented (catalog : Nat → List (List Nat)) (depth : Nat)
    (start : [] ∈ catalog 0)
    (tables : ∀ i < depth, ∀ p ∈ catalog i, ∃ edges,
      regular p = true ∧ checked p (catalog (i+1)) edges = true)
    {rows : List Nat} (legal : Legal rows) (distinct : rows.Nodup) (short : rows.length ≤ depth) :
    ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by
  induction legal with
  | empty => exact ⟨[],start,empty_iso⟩
  | @extend rows m previous bound linear lower upper budget ih =>
    have shorter : rows.length < depth := by simp only [List.length_cons] at short; omega
    have previousND := (List.nodup_cons.mp distinct).2
    obtain ⟨p,member,iso⟩ := ih previousND (Nat.le_of_lt shorter)
    obtain ⟨edges,regularity,checks⟩ := tables rows.length shorter p member
    exact advance iso previousND previous.bounds regularity checks bound linear lower upper budget

end E19CensusInduction
#print axioms E19CensusInduction.Legal.bounds
#print axioms E19CensusInduction.represented
