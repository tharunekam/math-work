prelude
import Init.Omega

namespace WheelWeightedTree

/-- A query has exactly one child per possible residue. -/
inductive Decision where
  | terminal
  | query (k : Nat) (child : Fin (k+1) → Decision)

private def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumFin n (fun i => f i.succ)

noncomputable def leaves : Decision → Nat :=
  Decision.rec 1 (fun k _ values => sumFin (k+1) values)

/-- Along each path, the product of the arities, times the initial scale,
    is at least the target. -/
def terminalBudget (target : Nat) : Decision → Nat → Prop :=
  Decision.rec (fun scale => target ≤ scale)
    (fun k _ children scale => ∀ i, children i (scale*(k+1)))

private theorem sum_le_scaled (n target scale : Nat) (f : Fin n → Nat)
    (each : ∀ i, target ≤ scale*f i) : n*target ≤ scale*sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have head := each 0
    have tail := ih (fun i => f i.succ) (fun i => each i.succ)
    rw [Nat.succ_mul,sumFin,Nat.mul_add]
    omega

/-- A threshold on every terminal path product gives a lower bound for
    the number of leaves even when later queries depend on earlier residues. -/
theorem leaves_cover_budget (t : Decision) :
    ∀ target scale, terminalBudget target t scale → target ≤ scale*leaves t := by
  induction t with
  | terminal =>
    intro target scale h
    simpa [leaves,terminalBudget] using h
  | query k cs ih =>
    intro target scale h
    have inside (i : Fin (k+1)) : target ≤ (scale*(k+1))*leaves (cs i) :=
      ih i target (scale*(k+1)) (h i)
    have lower := sum_le_scaled (k+1) target (scale*(k+1)) (fun i => leaves (cs i)) inside
    change target ≤ scale*sumFin (k+1) (fun i => leaves (cs i))
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using lower

theorem leaf_count_of_path_products (t : Decision) (target : Nat)
    (large : terminalBudget target t 1) : target ≤ leaves t := by
  simpa using leaves_cover_budget t target 1 large

#print axioms leaves_cover_budget
#print axioms leaf_count_of_path_products

end WheelWeightedTree
