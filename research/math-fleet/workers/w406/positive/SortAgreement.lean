import MathFleet.W406.ProofSort

namespace MathFleet.W406.ProofSort

private theorem insert_split (le : α → α → Bool) (x : α) (left right : List α)
    (before : ∀ y ∈ left, le x y = false) (after : ∀ y ∈ right, le x y = true) :
    insert le x (left ++ right) = left ++ x :: right := by
  induction left with
  | nil =>
    cases right with
    | nil => rfl
    | cons y ys => simp [insert, after y List.mem_cons_self]
  | cons y ys ih =>
    have h : le x y = false := before y List.mem_cons_self
    have tail : ∀ z ∈ ys, le x z = false := fun z hz => before z (List.mem_cons_of_mem _ hz)
    simp [insert, h, ih tail]

/-- Structural sorting returns exactly the same stable order as Lean's merge
sort for every transitive, total comparison. Distinct objects may have equal keys. -/
theorem sort_eq_mergeSort (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (xs : List α) :
    sort le xs = xs.mergeSort le := by
  induction xs with
  | nil => simp [sort]
  | cons a xs ih =>
    obtain ⟨left, right, full, tail, before⟩ := List.mergeSort_cons trans total a xs
    have pair := List.pairwise_mergeSort trans total (a::xs)
    rw [full] at pair
    have after := (List.pairwise_cons.mp (List.pairwise_append.mp pair).2.1).1
    rw [sort, ih, tail, full]
    apply insert_split
    · intro y hy
      simpa using before y hy
    · exact after

theorem sort_key_eq_mergeSort (key : α → Nat) (xs : List α) :
    sort (fun a b => Nat.ble (key a) (key b)) xs =
      xs.mergeSort (fun a b => Nat.ble (key a) (key b)) := by
  apply sort_eq_mergeSort
  · intro a b c hab hbc
    exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hab) (Nat.le_of_ble_eq_true hbc))
  · intro a b
    rcases Nat.le_total (key a) (key b) with h | h
    · simp [Nat.ble_eq_true_of_le h]
    · simp [Nat.ble_eq_true_of_le h]

end MathFleet.W406.ProofSort
