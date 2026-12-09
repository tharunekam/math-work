import E19MaskTable
import E19Packed

/-! From a compact checked coloring to the exact conclusion of the registered Fin 13 leaf. -/
namespace E19Packed
open E19Certificate

theorem coloring_of_packed (limit : ℕ) (cap : limit ≤ 13) (row : List ℕ × ℕ)
    (ok : good limit row = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun a => a.map e) = E19MaskTable.canon row.1)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19MaskTable.table_sound limit cap row.1 (unpack (keys row.1) row.2) ok e form minimum linear

theorem six_seven_model_coloring (row : List ℕ × ℕ) (mem : row ∈ sixSeven)
    (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun a => a.map e) = E19MaskTable.canon row.1)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  coloring_of_packed 12 (by decide) row (List.all_eq_true.mp sixSeven_checked row mem)
    e form minimum linear

end E19Packed
#print axioms E19Packed.coloring_of_packed
#print axioms E19Packed.six_seven_model_coloring
