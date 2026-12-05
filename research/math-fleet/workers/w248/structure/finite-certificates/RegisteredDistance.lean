import OMAStatements.S_mo_515077
import DistanceCertificate

open scoped MatrixGroups

namespace MO515077.RegisteredDistance

open OMA.S_mo_515077 DistanceCertificate

def edge (n : ℕ) (x y : SL(2, ZMod n)) : Prop := ∃ a ∈ generators n, a*x = y

private theorem path_of_list {n : ℕ} (w : List (SL(2, ZMod n)))
    (letters : ∀ a ∈ w, a ∈ generators n) : Path 1 (edge n) w.prod w.length := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    apply Path.step (ih (fun b hb => letters b (List.mem_cons_of_mem _ hb)))
    exact ⟨a, letters a (by simp), rfl⟩

theorem path_iff_word {n d : ℕ} {x : SL(2, ZMod n)} :
    Path 1 (edge n) x d ↔ HasWordOfLength n x d := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | @step x y e _ hxy ih =>
      obtain ⟨w, hw, letters, prod⟩ := ih
      obtain ⟨a, ha, rfl⟩ := hxy
      refine ⟨a :: w, by simp [hw], ?_, by simp [prod]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ha
      · exact letters _ h
  · rintro ⟨w, rfl, letters, rfl⟩
    exact path_of_list w letters

theorem sphere_iff {n d : ℕ} {x : SL(2, ZMod n)}
    {label : SL(2, ZMod n) → ℕ} (cert : Certificate 1 (edge n) label) :
    (HasWordOfLength n x d ∧ ∀ e < d, ¬ HasWordOfLength n x e) ↔ label x = d := by
  simpa only [path_iff_word] using exact_distance cert x d

theorem layerSize_eq_card {n : ℕ} {label : SL(2, ZMod n) → ℕ}
    (cert : Certificate 1 (edge n) label) (d : ℕ) :
    layerSize n d = Nat.card {x : SL(2, ZMod n) // label x = d} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun _ => sphere_iff cert)

/-- A certificate can be checked using a recorded predecessor for each vertex.
The origin is checked separately by the zero and Lipschitz tests. -/
theorem of_predecessors {n : ℕ} {label : SL(2, ZMod n) → ℕ}
    (pred : SL(2, ZMod n) → SL(2, ZMod n)) (start : label 1 = 0)
    (zero : ∀ x, label x = 0 → x = 1)
    (bound : ∀ x a, a ∈ generators n → label (a*x) ≤ label x + 1)
    (back : ∀ y, 0 < label y → label (pred y) + 1 = label y ∧ edge n (pred y) y) :
    Certificate 1 (edge n) label where
  start := start
  zero := zero
  bound := by
    rintro x y ⟨a, ha, rfl⟩
    exact bound _ _ ha
  previous := by
    intro y d h
    have ⟨he, hed⟩ := back y (by omega)
    exact ⟨pred y, by omega, hed⟩

#print axioms path_iff_word
#print axioms sphere_iff
#print axioms layerSize_eq_card
#print axioms of_predecessors

end MO515077.RegisteredDistance
