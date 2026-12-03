import Common

namespace A379773.FiniteBank

structure Row where
  amount : ℕ
  benefit : ℕ
  exponents : List ℕ

def Row.Valid (r : Row) : Prop :=
  Admissible r.exponents ∧ value r.exponents = r.amount ∧
    score r.exponents = r.benefit

instance (es : List ℕ) : Decidable (Admissible es) := by
  unfold Admissible
  infer_instance

instance (r : Row) : Decidable (Row.Valid r) := by
  unfold Row.Valid
  infer_instance

inductive Tree where
  | empty
  | node (row : Row) (left right : Tree)

def Tree.Valid : Tree → Prop
  | .empty => True
  | .node r l h => r.Valid ∧ l.Valid ∧ h.Valid

def search (x y : ℕ) : Tree → Bool
  | .empty => false
  | .node r l h =>
      if r.amount < x then
        if y ≤ r.benefit then true else search x y h
      else search x y l

theorem search_sound (t : Tree) (ht : t.Valid) (x y : ℕ) :
    search x y t = true →
      ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w := by
  induction t with
  | empty => simp [search]
  | node r l h il ih =>
    obtain ⟨⟨ha, hv, hs⟩, hl, hh⟩ := ht
    by_cases hx : r.amount < x
    · by_cases hy : y ≤ r.benefit
      · intro _
        exact ⟨r.exponents, ha, hv ▸ hx, hs ▸ hy⟩
      · simpa only [search, if_pos hx, if_neg hy] using ih hh
    · simpa only [search, if_neg hx] using il hl

end A379773.FiniteBank
