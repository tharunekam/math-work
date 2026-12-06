import W51WallMassSearch

/-! Exact finite-population obstruction for the width-free GE2 language.
Higher bits are unrestricted. A witness attains the preceding even horizon. -/
namespace W51.WallMass24

open W51.WallMassSearch

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def witness : Nat := 642398711477438006051094

theorem certificate : rejects 24 81 0 10 0 0=true := by decide +kernel

theorem any_width (n m : Nat) (large : 41≤m) (few : weight n 81≤24) : ¬GE2 n m :=
  population_obstruction 24 81 certificate n m (by omega) few

theorem no_immortal (n : Nat) (few : ∀ H, weight n H≤24) : ¬∀ m, GE2 n m := by
  intro all
  exact any_width n 41 (Nat.le_refl _) (few _) (all _)

private theorem odds : ∀ j : Fin 40, bit witness (2*j.val+1)=true := by decide +kernel
private theorem pairs : ∀ j : Fin 39, (bit witness (2*j.val) || bit witness (2*j.val+2))=true :=
  by decide +kernel
private theorem states : ∀ j : Fin 80, (run witness j.val).isSome=true := by decide +kernel

theorem attained : GE2 witness 40 ∧ weight witness 81≤24 ∧ witness<2^81 := by
  refine ⟨⟨⟨fun _ => by decide +kernel,fun j hj => odds ⟨j,hj⟩,fun j hj => pairs ⟨j,by omega⟩⟩,
    fun j hj => states ⟨j,hj⟩⟩,?_,?_⟩ <;> decide +kernel

#print axioms certificate
#print axioms any_width
#print axioms no_immortal
#print axioms attained
end W51.WallMass24
