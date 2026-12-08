import Init

namespace E107VerifiedSelection

private def chooseFrom (keep : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
    if keep i then x :: chooseFrom keep (i+1) xs else chooseFrom keep (i+1) xs

private theorem chooseFrom_mem (keep : Nat → Bool) {x : α} (xs : List α) :
    ∀ i, x ∈ chooseFrom keep i xs → x ∈ xs := by
  induction xs with
  | nil => simp [chooseFrom]
  | cons y ys ih =>
    intro i h
    unfold chooseFrom at h
    split at h
    · rcases List.mem_cons.mp h with e | rest
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (ih _ rest)
    · exact List.mem_cons_of_mem _ (ih _ h)

/-- Retain exactly the clauses whose original zero-based indices the mask selects. -/
def select (mask : Nat) (rows : Array α) : Array α :=
  (chooseFrom mask.testBit 0 rows.toList).toArray

theorem all_selected {P : α → Prop} {rows : Array α}
    (all : ∀ x ∈ rows, P x) (mask : Nat) : ∀ x ∈ select mask rows, P x := by
  intro x hx
  apply all x
  have mem : x ∈ chooseFrom mask.testBit 0 rows.toList := by
    simpa only [select,List.mem_toArray] using hx
  have orig := chooseFrom_mem mask.testBit rows.toList 0 mem
  exact Array.mem_toList_iff.mp orig

#print axioms all_selected
end E107VerifiedSelection

namespace E107VerifiedSelection

theorem all_selected_append {P : α → Prop} {rows extras : Array α}
    (all : ∀ x ∈ rows ++ extras, P x) (mask : Nat) :
    ∀ x ∈ select mask rows ++ extras, P x := by
  intro x hx
  rcases Array.mem_append.mp hx with left | right
  · apply all_selected (fun a ha => all a (Array.mem_append.mpr (Or.inl ha))) mask x left
  · exact all x (Array.mem_append.mpr (Or.inr right))

#print axioms all_selected_append
end E107VerifiedSelection
