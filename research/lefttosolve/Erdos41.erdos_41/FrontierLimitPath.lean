module
prelude
public import FrontierApproximation
public import FrontierCanonicalCounterexample

@[expose] public section
namespace Erdos41.FrontierLimitPath

/-- The finite-horizon approximating row after taking n successive decisions
from the same horizon parameter. This runs even for seeds without an extension. -/
def rows (d : Nat → Nat) (depth : Nat) (r : List Nat) (h : Nat) : Nat → List Nat
  | 0 => r
  | n+1 => let prev := rows d depth r h n
           FrontierApproximation.first d (depth+n) prev h::prev

def guess (d : Nat → Nat) (depth : Nat) (r : List Nat) (h n : Nat) : Nat :=
  FrontierApproximation.first d (depth+n) (rows d depth r h n) h

private theorem depth_eq {d : Nat → Nat} (s : FrontierCanonicalPath.Node d) (n : Nat) :
    (FrontierCanonicalPath.orbit s n).depth=s.depth+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [FrontierCanonicalPath.orbit,FrontierCanonicalPath.step,ih,Nat.add_assoc]

/-- Every finite prefix of the same canonical infinite sequence stabilizes
uniformly under a single increasing lookahead parameter. -/
theorem prefix_stabilizes {d : Nat → Nat} (s : FrontierCanonicalPath.Node d) (n : Nat) :
    ∃H, ∀h,H≤h → rows d s.depth s.row h n=(FrontierCanonicalPath.orbit s n).row := by
  induction n with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih
    let t := FrontierCanonicalPath.orbit s n
    obtain ⟨B,hB⟩ := FrontierApproximation.stabilizes_all d t.depth t.row t.ordered t.b3 t.viable
    refine ⟨max A B,fun h ab => ?_⟩
    have prev := hA h (Nat.le_trans (Nat.le_max_left _ _) ab)
    have next := hB h (Nat.le_trans (Nat.le_max_right _ _) ab)
    change FrontierApproximation.first d (s.depth+n) (rows d s.depth s.row h n) h::
      rows d s.depth s.row h n=FrontierCanonicalPath.value t::t.row
    rw [prev,← depth_eq s n]
    exact congrArg (fun x => x::t.row) next

theorem coordinate_stabilizes {d : Nat → Nat} (s : FrontierCanonicalPath.Node d) (n : Nat) :
    ∃H,∀h,H≤h → guess d s.depth s.row h n=FrontierCanonicalPath.seq s n := by
  obtain ⟨H,stable⟩ := prefix_stabilizes s (n+1)
  refine ⟨H,fun h large => ?_⟩
  have out := stable h large
  exact (List.cons.inj out).1

/-- If a deadline function has any infinite strictly increasing B₃ witness,
it has one computed as the pointwise eventual value of this explicit family
of finite searches. No bound on the stabilization time is needed. -/
theorem witness {d : Nat → Nat} (alive : FrontierViability.Viable d 0 []) :
    ∃f : Nat → Nat, (∀i j,i<j → f i<f j) ∧ (∀i,f i≤d (i+1)) ∧
      PrefixTransplant.B3 (fun a => ∃i,f i=a) ∧ ∀i,∃H,∀h,H≤h → guess d 0 [] h i=f i := by
  have old : PrefixTransplant.B3 (fun a => a∈([] : List Nat)) := by
    intro u v hu _ hl _ _
    cases u with
    | nil => simp at hl
    | cons a as => exact False.elim (by simpa using hu a (by simp))
  let s : FrontierCanonicalPath.Node d := ⟨0,[],by simp,old,alive⟩
  have data := FrontierCanonicalPath.infinite s
  exact ⟨FrontierCanonicalPath.seq s,data.1,fun i => by simpa only [s,Nat.zero_add] using data.2.1 i,
    data.2.2,coordinate_stabilizes s⟩

end Erdos41.FrontierLimitPath
#print axioms Erdos41.FrontierLimitPath.prefix_stabilizes
#print axioms Erdos41.FrontierLimitPath.witness
