module
public import ProjectionFinish
public section
namespace Erdos132.Coverage.ProjectionModelFinish

open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin
open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.ReducedExcluded

/-- A positive terminal identifies a particular complete model as well as its embedding. -/
@[expose] def check (parent : Nat) (target : Id) (t : Triple) (w : Nat) : Bool :=
  (ProfileRules.modelId w == target) && TriangleOutcomes.check parent excluded t w

theorem classify (parent : Nat) (target : Id) (profiles : List Profile) (adjacency : Adjacency)
    (words : List Nat)
    (singles : ∀ p : Profile, p ∈ profiles ∨ Forbidden (graph (extensions false parent 0 p.val 0)))
    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x ∈ profiles → y ∈ profiles →
      ⟨y,c⟩ ∈ adjacency x ∨ Forbidden (graph (extensions true parent x.val y.val c)))
    (joined : verifyList (check parent target) (triangles profiles adjacency) words = true)
    (t : Triple) : Forbidden (ambient parent t) ∨
      Embeds (model (sites target) (codes target)) (ambient parent t) := by
  rcases singles t.x with hx | neg
  case inr => exact Or.inl (lift_forbidden neg (embed_x _ _))
  rcases singles t.y with hy | neg
  case inr => exact Or.inl (lift_forbidden neg (embed_y _ _))
  rcases singles t.z with hz | neg
  case inr => exact Or.inl (lift_forbidden neg (embed_z _ _))
  rcases pairs t.x t.y t.xy hx hy with hxy | neg
  case inr => exact Or.inl (lift_forbidden neg (embed_xy _ _))
  rcases pairs t.x t.z t.xz hx hz with hxz | neg
  case inr => exact Or.inl (lift_forbidden neg (embed_xz _ _))
  rcases pairs t.y t.z t.yz hy hz with hyz | neg
  case inr => exact Or.inl (lift_forbidden neg (embed_yz _ _))
  obtain ⟨w, checked⟩ := classified_of_check profiles adjacency (check parent target) words joined t hx ⟨hxy,hxz,hyz⟩
  have cert := Bool.and_eq_true_iff.mp checked
  have same : ProfileRules.modelId w = target := by simpa using cert.1
  have verified := of_decide_eq_true (Bool.and_eq_true_iff.mp cert.2).2
  have full := ProfileGraph.fullValid verified (by intro v i c eq; simpa using eq)
  exact Or.inr (same ▸ embeds_of_full full)

end Erdos132.Coverage.ProjectionModelFinish
#print axioms Erdos132.Coverage.ProjectionModelFinish.classify
