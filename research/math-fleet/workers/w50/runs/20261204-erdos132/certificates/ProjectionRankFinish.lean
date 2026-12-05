module
public import ProjectionRankDescent
public import ProjectionReducedFinish
public section
namespace Erdos132.Coverage.ProjectionRankFinish

open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionReroot Erdos132.Coverage.ProfileOrbit
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell

abbrev Step (rank : Id → Nat) (r : Id) (t : Triple) :=
  Classified (ambient (codes r) t) ∨ ProjectionRankDescent.Lower rank r (ambient (codes r) t)

@[expose] def reduces (rank : Id → Nat) (r : Id) (e : ProjectionRerootCatalog.Entry) : Bool :=
  (e.root == r) && ProjectionRankDescent.check rank e

theorem original_or_step (rank : Id → Nat) (r : Id) (original kept : List Profile)
    (entries : List ProjectionRerootCatalog.Entry)
    (checked : entries.all (reduces rank r) = true)
    (covers : original.all (ProjectionReducedFinish.retainedOrDecreases kept entries) = true)
    (single : ∀ p : Profile, p ∈ original ∨ Forbidden (graph (extensions false (codes r) 0 p.val 0)))
    (t : Triple) (v : Fin 3) : pick t v ∈ kept ∨ Step rank r t := by
  rcases single (pick t v) with member | blocked
  · have part := List.all_eq_true.mp covers _ member
    unfold ProjectionReducedFinish.retainedOrDecreases at part
    rw [Bool.or_eq_true] at part
    rcases part with kept_mem | decreases
    · exact Or.inl (by simpa using kept_mem)
    · obtain ⟨e, entry_mem, equal⟩ := List.any_eq_true.mp decreases
      have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked e entry_mem)
      have same : e.root = r := by simpa using ok.1
      have profile : pick t v = e.profile := (by simpa using equal : e.profile = pick t v).symm
      rw [← same]
      exact Or.inr (Or.inr (ProjectionRankDescent.lower rank e ok.2 t v profile))
  · have embedded : Embeds (graph (extensions false (codes r) 0 (pick t v).val 0)) (ambient (codes r) t) := by
      have cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · exact embed_x _ _
      · exact embed_y _ _
      · exact embed_z _ _
    exact Or.inr (Or.inl (of_forbidden (lift_forbidden blocked embedded)))

theorem step (rank : Id → Nat) (r : Id) (original kept : List Profile)
    (entries : List ProjectionRerootCatalog.Entry) (adjacency : Adjacency) (words : List Nat)
    (checked : entries.all (reduces rank r) = true)
    (covers : original.all (ProjectionReducedFinish.retainedOrDecreases kept entries) = true)
    (singles : ∀ p : Profile, p ∈ original ∨ Forbidden (graph (extensions false (codes r) 0 p.val 0)))
    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x ∈ kept → y ∈ kept →
      ⟨y,c⟩ ∈ adjacency x ∨ Forbidden (graph (extensions true (codes r) x.val y.val c)))
    (joined : verifyList (TriangleOutcomes.check (codes r) excluded) (triangles kept adjacency) words = true)
    (t : Triple) : Step rank r t := by
  have singles' := original_or_step rank r original kept entries checked covers singles t
  rcases singles' 0 with hx | done
  case inr => exact done
  rcases singles' 1 with hy | done
  case inr => exact done
  rcases singles' 2 with hz | done
  case inr => exact done
  rcases pairs t.x t.y t.xy hx hy with xy | blocked
  case inr => exact Or.inl (of_forbidden (lift_forbidden blocked (embed_xy _ _)))
  rcases pairs t.x t.z t.xz hx hz with xz | blocked
  case inr => exact Or.inl (of_forbidden (lift_forbidden blocked (embed_xz _ _)))
  rcases pairs t.y t.z t.yz hy hz with yz | blocked
  case inr => exact Or.inl (of_forbidden (lift_forbidden blocked (embed_yz _ _)))
  obtain ⟨w, status, verified⟩ := TriangleOutcomes.classify kept adjacency (codes r) excluded words
    joined t hx ⟨xy,xz,yz⟩
  exact Or.inl ⟨_, status, embeds_of_full verified⟩

end Erdos132.Coverage.ProjectionRankFinish
#print axioms Erdos132.Coverage.ProjectionRankFinish.original_or_step
#print axioms Erdos132.Coverage.ProjectionRankFinish.step
