import EndpointPlacement

namespace W402.GrowthProgram.InverseCycle

def label (code : Nat) (i : Fin 16) : Nat :=
  (code >>> (5 * i.val)) % 32

def index (inverse vertex : Nat) : Nat :=
  (inverse >>> (4 * vertex)) % 16

def verify (board : Board) (code inverse : Nat) : Bool :=
  (List.finRange 16).all fun i =>
    decide (label code i < board.size ∧ index inverse (label code i) = i.val) &&
      adjacent board (label code i) (label code (i+1))

/-- The inverse table certifies distinctness in the same sixteen checks as the edges. -/
theorem ring_of_verified {V : Type u} {edge : V → V → Prop} {a b : V} {board : Board}
    (p : Placement edge a b board) {code inverse : Nat} (good : verify board code inverse = true) :
    ∃ f : Fin 16 → V, (∀ i j, f i = f j → i = j) ∧ ∀ i, edge (f i) (f (i+1)) := by
  have row (i : Fin 16) : (label code i < board.size ∧ index inverse (label code i) = i.val) ∧
      adjacent board (label code i) (label code (i+1)) = true := by
    have h := List.all_eq_true.mp good i (List.mem_finRange i)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
  refine ⟨fun i => p.name (label code i), ?_, ?_⟩
  · intro i j eq
    have eqLabel := p.injective _ _ (row i).1.1 (row j).1.1 eq
    exact Fin.ext ((row i).1.2.symm.trans ((congrArg (index inverse) eqLabel).trans (row j).1.2))
  · intro i
    have small : board.size < 22 := Nat.lt_of_le_of_lt p.small (by decide)
    exact (p.holds _ _ (Nat.lt_trans (row i).1.1 small)
      (Nat.lt_trans (row (i+1)).1.1 small) (row i).2).2.2

end W402.GrowthProgram.InverseCycle
#print axioms W402.GrowthProgram.InverseCycle.ring_of_verified
