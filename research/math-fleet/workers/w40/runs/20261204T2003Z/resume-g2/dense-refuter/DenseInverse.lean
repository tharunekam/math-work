import GuardedRows

namespace W40GuardedRows
open W40Atoms W40Coloring

def ordered : Atom → Bool
  | .inl (a,b,c) => decide (a<b ∧ b<c)
  | .inr (k,a,b) => decide (a<b ∧ (k=1 ∨ k=2 ∨ k=3 ∨ k=4))

private def testTriples (a : Fin 16) : Bool :=
  (List.finRange 16).all fun b => (List.finRange 16).all fun c =>
    decide (a < b → b < c → decode (index (.inl (a,b,c))) = .inl (a,b,c))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem allTriples : ∀ a : Fin 16, testTriples a = true := by decide +kernel

private def testPairs (k : Fin 12) : Bool :=
  (List.finRange 16).all fun a => (List.finRange 16).all fun b =>
    decide (a < b → decode (index (.inr (k,a,b))) = .inr (k,a,b))

private theorem pair1 : testPairs 1 = true := by decide +kernel
private theorem pair2 : testPairs 2 = true := by decide +kernel
private theorem pair3 : testPairs 3 = true := by decide +kernel
private theorem pair4 : testPairs 4 = true := by decide +kernel

theorem inverse {a : Atom} (ok : ordered a = true) : decode (index a) = a := by
  rcases a with ⟨a,b,c⟩|⟨k,a,b⟩
  · obtain ⟨ab,bc⟩ := of_decide_eq_true ok
    exact (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (allTriples a) b (List.mem_finRange _)) c (List.mem_finRange _))) ab bc
  · obtain ⟨ab,tag⟩ := of_decide_eq_true ok
    have tested : testPairs k = true := by
      rcases tag with rfl | rfl | rfl | rfl
      · exact pair1
      · exact pair2
      · exact pair3
      · exact pair4
    exact (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp tested a (List.mem_finRange _)) b (List.mem_finRange _))) ab

end W40GuardedRows
#print axioms W40GuardedRows.inverse
