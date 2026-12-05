module
prelude
public import FrontierLimitPath

@[expose] public section
namespace Erdos41.FrontierLookaheadMonotone

private theorem start_le (p : Nat → Bool) (fuel lo : Nat) :
    lo≤FrontierApproximation.firstFrom p fuel lo := by
  induction fuel generalizing lo with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases bit : p lo with
    | true => simp [FrontierApproximation.firstFrom,bit]
    | false =>
      have bound := ih (lo+1)
      simpa [FrontierApproximation.firstFrom,bit] using Nat.le_trans (Nat.le_succ lo) bound

private theorem firstFrom_mono (p q : Nat → Bool) (sub : ∀x,q x=true → p x=true) (fuel lo : Nat) :
    FrontierApproximation.firstFrom p fuel lo≤FrontierApproximation.firstFrom q fuel lo := by
  induction fuel generalizing lo with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases a : p lo with
    | true => simpa [FrontierApproximation.firstFrom,a] using start_le q (n+1) lo
    | false =>
      have b : q lo=false := by
        cases b : q lo with
        | false => rfl
        | true => have bad := sub lo b; simp [a] at bad
      simpa [FrontierApproximation.firstFrom,a,b] using ih (lo+1)

/-- Increasing lookahead can only raise the least admissible next entry,
including the cap-plus-one sentinel when there are no remaining choices. -/
theorem first_mono (d : Nat → Nat) (depth : Nat) (r : List Nat) {h k : Nat} (le : h≤k) :
    FrontierApproximation.first d depth r h≤FrontierApproximation.first d depth r k := by
  apply firstFrom_mono
  intro x hx
  have both : FrontierApproximation.admissible d depth r x=true ∧
      FrontierCandidates.empty d k (depth+1) (x::r)=false := by
    simpa only [FrontierApproximation.accepts,Bool.and_eq_true_iff,Bool.not_eq_true'] using hx
  have live : FrontierCandidates.empty d h (depth+1) (x::r)=false := by
    cases old : FrontierCandidates.empty d h (depth+1) (x::r) with
    | false => rfl
    | true =>
      have bad := FrontierHorizon.monotone d le (depth+1) (x::r) old
      simp [both.2] at bad
  simp [FrontierApproximation.accepts,both.1,live]

/-- During search, every finite choice is a certified lower bound on the
eventual least viable child of the row. -/
theorem lower (d : Nat → Nat) (depth : Nat) (r : List Nat) (ordered : r.Pairwise (· > ·))
    (valid : PrefixTransplant.B3 (fun a => a∈r)) (alive : FrontierViability.Viable d depth r)
    (h : Nat) :
    FrontierApproximation.first d depth r h≤FrontierViability.least d depth r ordered valid alive := by
  obtain ⟨H,stable⟩ := FrontierApproximation.stabilizes_all d depth r ordered valid alive
  have bound := first_mono d depth r (Nat.le_max_left h H)
  rw [stable (max h H) (Nat.le_max_right _ _)] at bound
  exact bound

/-- At the first changed coordinate the finite approximation always revises
upward. This statement also holds for a seed with no infinite extension. -/
theorem first_difference (d : Nat → Nat) (depth : Nat) (r : List Nat) {h k : Nat} (le : h≤k)
    (n : Nat) (same : FrontierLimitPath.rows d depth r h n=FrontierLimitPath.rows d depth r k n) :
    FrontierLimitPath.guess d depth r h n≤FrontierLimitPath.guess d depth r k n := by
  simp only [FrontierLimitPath.guess,same]
  exact first_mono d (depth+n) _ le

end Erdos41.FrontierLookaheadMonotone
#print axioms Erdos41.FrontierLookaheadMonotone.first_mono
#print axioms Erdos41.FrontierLookaheadMonotone.lower
#print axioms Erdos41.FrontierLookaheadMonotone.first_difference
