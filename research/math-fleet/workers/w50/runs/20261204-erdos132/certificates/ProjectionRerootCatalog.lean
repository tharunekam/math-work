module
public import ProjectionReroot
public section
namespace Erdos132.Coverage.ProjectionRerootCatalog
open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionDescent Erdos132.Coverage.ProjectionReroot

structure Entry where
  root : Id
  child : Id
  profile : Profile
  word : Nat
  inverse : Nat

@[expose] def check (e : Entry) : Bool :=
  decide (e.child.val < e.root.val) && (sites e.child == 6) && !excluded e.child &&
    decide (ProjectionReroot.Valid (codes e.root) (codes e.child) e.profile e.word e.inverse)

theorem lower (e : Entry) (checked : check e = true) (t : Triple) (v : Fin 3)
    (profile : pick t v = e.profile) : Lower e.root (ambient (codes e.root) t) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at checked
  refine ⟨e.child, checked.1.1.1, checked.1.1.2, checked.1.2, ?_⟩
  apply inside (codes e.root) (codes e.child) t v e.word e.inverse
  rw [profile]
  exact checked.2

end Erdos132.Coverage.ProjectionRerootCatalog
#print axioms Erdos132.Coverage.ProjectionRerootCatalog.lower
