module
public import TriangleJoin
public section
namespace Erdos132.Coverage.TriangleJoin

/-- Consume exactly one soundness witness per enumerated row, preserving order. -/
@[expose] def verifyList {α : Type} (test : α → Nat → Bool) : List α → List Nat → Bool
  | [], [] => true
  | t::ts, w::ws => test t w && verifyList test ts ws
  | _, _ => false

theorem mem_of_verify {α : Type} (test : α → Nat → Bool) (ts : List α) (ws : List Nat)
    (hv : verifyList test ts ws = true) (t : α) (ht : t ∈ ts) : ∃ w, test t w = true := by
  induction ts generalizing ws with
  | nil => simp at ht
  | cons a as ih =>
    cases ws with
    | nil => simp [verifyList] at hv
    | cons w rest =>
      obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp hv
      rcases List.mem_cons.mp ht with same | tail
      · subst t
        exact ⟨w,first⟩
      · exact ih rest more tail

theorem classified_of_check (profiles : List Profile) (a : Adjacency) (test : Triple → Nat → Bool)
    (ws : List Nat) (hv : verifyList test (triangles profiles a) ws = true)
    (t : Triple) (hroot : t.x ∈ profiles) (h : compatible a t) : ∃ w, test t w = true :=
  mem_of_verify test _ ws hv t (mem_triangles t hroot h)

end Erdos132.Coverage.TriangleJoin
#print axioms Erdos132.Coverage.TriangleJoin.classified_of_check
