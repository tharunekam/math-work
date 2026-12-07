module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Count
public import Init.Omega

@[expose] public section
namespace Erdos41.AngularGridCoupling

def mismatch (coarse fine : Nat → Nat) (edge : Nat × Nat) : Bool :=
  decide (coarse edge.1 = coarse edge.2 ∧ fine edge.1 ≠ fine edge.2)

def outside (coarse fine mode : Nat → Nat) (x : Nat) : Bool :=
  decide (fine x ≠ mode (coarse x))

theorem point (coarse fine mode : Nat → Nat) (edge : Nat × Nat)
    (cross : mismatch coarse fine edge) :
    outside coarse fine mode edge.1 ∨ outside coarse fine mode edge.2 := by
  have h : coarse edge.1 = coarse edge.2 ∧ fine edge.1 ≠ fine edge.2 :=
    of_decide_eq_true cross
  rcases Decidable.em (fine edge.1 = mode (coarse edge.1)) with hl|hl
  · right
    apply decide_eq_true
    intro hr
    exact h.2 (hl.trans ((congrArg mode h.1).trans hr.symm))
  · exact Or.inl (decide_eq_true hl)

private theorem both (coarse fine mode : Nat → Nat) (rows : List (Nat × Nat)) :
    rows.countP (mismatch coarse fine) ≤
      (rows.map Prod.fst).countP (outside coarse fine mode) +
      (rows.map Prod.snd).countP (outside coarse fine mode) := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons e rest ih =>
    have hm := point coarse fine mode e
    simp only [List.map_cons,List.countP_cons]
    cases hm₀ : mismatch coarse fine e <;>
      cases hl : outside coarse fine mode e.1 <;>
      cases hr : outside coarse fine mode e.2 <;>
      simp_all <;> omega

/-- For every finite equal-marginal coupling, a coarse-cell coincidence with a
fine mismatch charges at least one endpoint outside the chosen modal child. -/
theorem modal_budget (coarse fine mode : Nat → Nat) (rows : List (Nat × Nat))
    (equal_marginals : (rows.map Prod.fst).Perm (rows.map Prod.snd)) :
    rows.countP (mismatch coarse fine) ≤
      2 * (rows.map Prod.fst).countP (outside coarse fine mode) := by
  have slots := both coarse fine mode rows
  have same := List.Perm.countP_eq (outside coarse fine mode) equal_marginals
  omega

end Erdos41.AngularGridCoupling
#print axioms Erdos41.AngularGridCoupling.point
#print axioms Erdos41.AngularGridCoupling.modal_budget
