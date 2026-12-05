module
public import ProjectionRerootCatalog
public section
namespace Erdos132.Coverage.ProjectionReducedFinish

open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionDescent Erdos132.Coverage.ProjectionReroot
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.ProfileOrbit

@[expose] def reduces (r : Id) (e : ProjectionRerootCatalog.Entry) : Bool :=
  (e.root == r) && ProjectionRerootCatalog.check e

@[expose] def retainedOrDecreases (kept : List Profile) (es : List ProjectionRerootCatalog.Entry)
    (p : Profile) : Bool := kept.contains p || es.any (fun e => e.profile == p)

theorem keep_or_lower (r : Id) (original kept : List Profile) (es : List ProjectionRerootCatalog.Entry)
    (valid : es.all (reduces r) = true)
    (covers : original.all (retainedOrDecreases kept es) = true)
    (t : Triple) (v : Fin 3) (live : pick t v ∈ original) :
    pick t v ∈ kept ∨ Lower r (ambient (codes r) t) := by
  have check := List.all_eq_true.mp covers _ live
  unfold retainedOrDecreases at check
  rw [Bool.or_eq_true] at check
  rcases check with pos | desc
  · exact Or.inl (by simpa using pos)
  · obtain ⟨e, mem, matchEq⟩ := List.any_eq_true.mp desc
    have good := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid e mem)
    have root : e.root = r := of_decide_eq_true (by simpa using good.1)
    have profile : pick t v = e.profile := (by simpa using matchEq : e.profile=pick t v).symm
    rw [← root]
    exact Or.inr (ProjectionRerootCatalog.lower e good.2 t v profile)

abbrev Step (r : Id) (t : Triple) := Classified (ambient (codes r) t) ∨ Lower r (ambient (codes r) t)

theorem single_or_step (r : Id) (original kept : List Profile) (es : List ProjectionRerootCatalog.Entry)
    (valid : es.all (reduces r) = true)
    (covers : original.all (retainedOrDecreases kept es) = true)
    (singles : ∀ p : Profile, p ∈ original ∨ Forbidden (graph (extensions false (codes r) 0 p.val 0)))
    (t : Triple) (v : Fin 3) : pick t v ∈ kept ∨ Step r t := by
  rcases singles (pick t v) with live | forbidden
  · rcases keep_or_lower r original kept es valid covers t v live with yes | lower
    · exact Or.inl yes
    · exact Or.inr (Or.inr lower)
  · have embedded : Embeds (graph (extensions false (codes r) 0 (pick t v).val 0)) (ambient (codes r) t) := by
      have cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · exact embed_x _ _
      · exact embed_y _ _
      · exact embed_z _ _
    exact Or.inr (Or.inl (of_forbidden (lift_forbidden forbidden embedded)))

theorem step (r : Id) (original kept : List Profile) (es : List ProjectionRerootCatalog.Entry)
    (adjacency : Adjacency) (words : List Nat)
    (valid : es.all (reduces r) = true)
    (covers : original.all (retainedOrDecreases kept es) = true)
    (singles : ∀ p : Profile, p ∈ original ∨ Forbidden (graph (extensions false (codes r) 0 p.val 0)))
    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x ∈ kept → y ∈ kept →
      ⟨y,c⟩ ∈ adjacency x ∨ Forbidden (graph (extensions true (codes r) x.val y.val c)))
    (checked : verifyList (TriangleOutcomes.check (codes r) excluded) (triangles kept adjacency) words = true)
    (t : Triple) : Step r t := by
  rcases single_or_step r original kept es valid covers singles t 0 with hx | done
  case inr => exact done
  rcases single_or_step r original kept es valid covers singles t 1 with hy | done
  case inr => exact done
  rcases single_or_step r original kept es valid covers singles t 2 with hz | done
  case inr => exact done
  rcases pairs t.x t.y t.xy hx hy with xy | bad
  case inr => exact Or.inl (of_forbidden (lift_forbidden bad (embed_xy _ _)))
  rcases pairs t.x t.z t.xz hx hz with xz | bad
  case inr => exact Or.inl (of_forbidden (lift_forbidden bad (embed_xz _ _)))
  rcases pairs t.y t.z t.yz hy hz with yz | bad
  case inr => exact Or.inl (of_forbidden (lift_forbidden bad (embed_yz _ _)))
  obtain ⟨w, status, verified⟩ := TriangleOutcomes.classify kept adjacency (codes r) excluded words
    checked t hx ⟨xy,xz,yz⟩
  exact Or.inl ⟨_, status, embeds_of_full verified⟩

end Erdos132.Coverage.ProjectionReducedFinish
#print axioms Erdos132.Coverage.ProjectionReducedFinish.keep_or_lower
#print axioms Erdos132.Coverage.ProjectionReducedFinish.step
