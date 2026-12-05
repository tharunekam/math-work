module
public import ProjectionRerootCatalog
public section
namespace Erdos132.Coverage.ProjectionRankDescent

open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionReroot

@[expose] def Lower (rank : Id → Nat) (r : Id) (G : Graph 9) : Prop :=
  ∃ j : Id, rank j < rank r ∧ sites j = 6 ∧ excluded j = false ∧
    ∃ t : Triple, Embeds (ambient (codes j) t) G

theorem universal (rank : Id → Nat)
    (step : ∀ r : Id, sites r = 6 → excluded r = false → ∀ t : Triple,
      Classified (ambient (codes r) t) ∨ Lower rank r (ambient (codes r) t)) :
    ∀ r : Id, sites r = 6 → excluded r = false → ∀ t : Triple,
      Classified (ambient (codes r) t) := by
  have go (n : Nat) : ∀ r : Id, rank r = n → sites r = 6 → excluded r = false → ∀ t : Triple,
      Classified (ambient (codes r) t) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro r eq six live t
      rcases step r six live t with yes | ⟨j, lt, jsix, jlive, t', embedded⟩
      · exact yes
      · exact ProjectionDescent.classified_of_embedding embedded
          (ih (rank j) (eq ▸ lt) j rfl jsix jlive t')
  intro r
  exact go (rank r) r rfl

@[expose] def check (rank : Id → Nat) (e : ProjectionRerootCatalog.Entry) : Bool :=
  decide (rank e.child < rank e.root) && (sites e.child == 6) && !excluded e.child &&
    decide (ProjectionReroot.Valid (codes e.root) (codes e.child) e.profile e.word e.inverse)

theorem lower (rank : Id → Nat) (e : ProjectionRerootCatalog.Entry) (ok : check rank e = true)
    (t : Triple) (v : Fin 3) (profile : pick t v = e.profile) :
    Lower rank e.root (ambient (codes e.root) t) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at ok
  refine ⟨e.child, ok.1.1.1, ok.1.1.2, ok.1.2, ?_⟩
  apply inside (codes e.root) (codes e.child) t v e.word e.inverse
  rw [profile]
  exact ok.2

end Erdos132.Coverage.ProjectionRankDescent
#print axioms Erdos132.Coverage.ProjectionRankDescent.universal
#print axioms Erdos132.Coverage.ProjectionRankDescent.lower
