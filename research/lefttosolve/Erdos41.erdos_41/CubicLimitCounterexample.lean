module
prelude
public import FrontierLimitPath
public import FrontierRationalMinimax

@[expose] public section
namespace Erdos41.CubicLimitCounterexample

/-- A counterexample sequence with a cubic bound and a uniform computable
finite-search approximation for every coordinate. -/
def ExistsAt (D : Nat) : Prop :=
  ∃f : Nat → Nat, (∀i j,i<j → f i<f j) ∧ (∀i,f i≤D*(i+1)^3) ∧
    PrefixTransplant.B3 (fun a => ∃i,f i=a) ∧
    ∀i,∃H,∀h,H≤h → FrontierLimitPath.guess (fun t => D*t^3) 0 [] h i=f i

theorem failure_iff :
    (¬∀D : Nat,∃n : Nat, FrontierCandidates.empty (fun i => D*i^3) n 0 []=true) ↔
      ∃D, ExistsAt D := by
  constructor
  · intro fail
    obtain ⟨D,never⟩ := Classical.not_forall.mp fail
    have live : FrontierViability.Viable (fun i => D*i^3) 0 [] := by
      intro n
      cases b : FrontierCandidates.empty (fun i => D*i^3) n 0 [] with
      | false => rfl
      | true => exact False.elim (never ⟨n,b⟩)
    exact ⟨D,FrontierLimitPath.witness live⟩
  · rintro ⟨D,f,ordered,bounded,b3,_⟩ allD
    have live := (FrontierCanonicalCounterexample.exact (fun i => D*i^3)).mpr
      ⟨f,ordered,bounded,b3⟩
    obtain ⟨n,dead⟩ := allD D
    have alive := live n
    simp [dead] at alive

/-- Boundedness of the exact attained sequence of global finite minimax
values implies a limit-computable infinite witness, and conversely. -/
theorem bounded_minimax_iff :
    (∃D : Nat,∀n,FrontierMinimax.numerator (FrontierRationalMinimax.common n) n≤
      D*FrontierRationalMinimax.common n) ↔ ∃D, ExistsAt D := by
  rw [← failure_iff]
  constructor
  · rintro ⟨D,limit⟩ allD
    obtain ⟨n,gt⟩ := (FrontierRationalMinimax.unbounded_iff.mp allD) D
    exact Nat.not_lt_of_ge (limit n) gt
  · intro fail
    have noGrowth := fun growth => fail (FrontierRationalMinimax.unbounded_iff.mpr growth)
    obtain ⟨D,never⟩ := Classical.not_forall.mp noGrowth
    exact ⟨D,fun n => Nat.le_of_not_gt (fun gt => never ⟨n,gt⟩)⟩

end Erdos41.CubicLimitCounterexample
#print axioms Erdos41.CubicLimitCounterexample.failure_iff
#print axioms Erdos41.CubicLimitCounterexample.bounded_minimax_iff
