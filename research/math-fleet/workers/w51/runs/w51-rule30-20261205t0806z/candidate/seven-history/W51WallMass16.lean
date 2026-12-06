import W51WallMassSearch

/-! Exact finite-population obstruction for the width-free GE2 language.
Higher bits are unrestricted. A witness attains the preceding even horizon. -/
namespace W51.WallMass16

open W51.WallMassSearch

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def witness : Nat := 189121918550294

theorem certificate : rejects 16 56 0 10 0 0=true := by decide +kernel

theorem any_width (n m : Nat) (large : 28≤m) (few : weight n 56≤16) : ¬GE2 n m :=
  population_obstruction 16 56 certificate n m (by omega) few

theorem no_immortal (n : Nat) (few : ∀ H, weight n H≤16) : ¬∀ m, GE2 n m := by
  intro all
  exact any_width n 28 (Nat.le_refl _) (few _) (all _)

private theorem odds : ∀ j : Fin 27, bit witness (2*j.val+1)=true := by decide +kernel
private theorem pairs : ∀ j : Fin 26, (bit witness (2*j.val) || bit witness (2*j.val+2))=true :=
  by decide +kernel
private theorem states : ∀ j : Fin 54, (run witness j.val).isSome=true := by decide +kernel

theorem attained : GE2 witness 27 ∧ weight witness 56≤16 ∧ witness<2^56 := by
  refine ⟨⟨⟨fun _ => by decide +kernel,fun j hj => odds ⟨j,hj⟩,fun j hj => pairs ⟨j,by omega⟩⟩,
    fun j hj => states ⟨j,hj⟩⟩,?_,?_⟩ <;> decide +kernel

#print axioms certificate
#print axioms any_width
#print axioms no_immortal
#print axioms attained
end W51.WallMass16
