import ResolutionPages

namespace Erdos142Interval90.CatalogueCNF
open Std.Sat FourTermInterval

/-- Every checked row follows from progression-freeness, the lower population
threshold and the exclusion of the named supports. A subcollection can prove
intermediate resolution lemmas before the complete refutation is assembled. -/
theorem eval_marked {s : Nat → Bool} {n k : Nat} {catalogue : List Nat}
    (rows : List MarkedRow) (tags : Nat → Atom)
    (annotations : rows.all (annotation n k catalogue tags) = true)
    (free : Free s n) (enough : k ≤ count s 0 n)
    (omitted : ∀ m ∈ catalogue, ¬ Contains s n m) :
    (numericFormula rows).eval (fun j => atomValue s (tags j)) = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  let c := (numericFormula rows).clauses[i]
  have inArray : c ∈ (numericFormula rows).clauses := Array.getElem_mem hi
  have mem : c ∈ rows.map Prod.snd := by simpa [numericFormula] using inArray
  obtain ⟨⟨origin,row⟩,hit,same⟩ := List.mem_map.mp mem
  have info := List.all_eq_true.mp annotations (origin,row) hit
  simp only [annotation,Bool.and_eq_true,decide_eq_true_eq] at info
  change c.eval _ = true
  rw [decode_eval]
  have matchRow := info.2
  change row = c at same
  rw [←same]
  exact normalize_sound matchRow (row_holds free enough omitted origin (of_legal_flag info.1))

#print axioms eval_marked
end Erdos142Interval90.CatalogueCNF
