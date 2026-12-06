import W51WallMassSearch

/-! Exact finite-population obstruction for the width-free GE2 language.
Higher bits are unrestricted. A witness attains the preceding even horizon. -/
namespace W51.WallMass8

open W51.WallMassSearch

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def witness : Nat := 4604182

theorem certificate : rejects 8 24 0 10 0 0=true := by decide +kernel

theorem any_width (n m : Nat) (large : 12≤m) (few : weight n 24≤8) : ¬GE2 n m :=
  population_obstruction 8 24 certificate n m (by omega) few

theorem no_immortal (n : Nat) (few : ∀ H, weight n H≤8) : ¬∀ m, GE2 n m := by
  intro all
  exact any_width n 12 (Nat.le_refl _) (few _) (all _)

private theorem odds : ∀ j : Fin 11, bit witness (2*j.val+1)=true := by decide +kernel
private theorem pairs : ∀ j : Fin 10, (bit witness (2*j.val) || bit witness (2*j.val+2))=true :=
  by decide +kernel
private theorem states : ∀ j : Fin 22, (run witness j.val).isSome=true := by decide +kernel

theorem attained : GE2 witness 11 ∧ weight witness 24≤8 ∧ witness<2^24 := by
  refine ⟨⟨⟨fun _ => by decide +kernel,fun j hj => odds ⟨j,hj⟩,fun j hj => pairs ⟨j,by omega⟩⟩,
    fun j hj => states ⟨j,hj⟩⟩,?_,?_⟩ <;> decide +kernel

#print axioms certificate
#print axioms any_width
#print axioms no_immortal
#print axioms attained
end W51.WallMass8
