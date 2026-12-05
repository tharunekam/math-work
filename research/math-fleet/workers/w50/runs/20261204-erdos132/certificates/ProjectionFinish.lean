module
public import ProjectionTarget
public import TriangleOutcomes
public section
namespace Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.TriangleJoin
open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionCovered
open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxHeartbeats 1000000
@[expose] def ambient (parent : Nat) (t : Triple) : Graph 9 :=
  ProfileGraph.graph (t:=3) (by decide) parent id (TriangleOutcomes.incoming t) (TriangleOutcomes.cross t)
@[expose] def singleSite (a : Fin 3) (i : Fin 7) : Fin 9 :=
  ⟨if i.val<6 then i.val else 6+a.val,by split <;> omega⟩
@[expose] def pairSite (a b : Fin 3) (i : Fin 8) : Fin 9 :=
  ⟨if i.val<6 then i.val else if i.val=6 then 6+a.val else 6+b.val,by split <;> first | omega | split <;> omega⟩
theorem embed_x (parent : Nat) (t : Triple) :
    Embeds (graph (extensions false parent 0 t.x.val 0)) (ambient parent t) := by
  change @Embeds 7 9 (graph (extensions false parent 0 t.x.val 0)) (ambient parent t)
  refine ⟨singleSite 0,id,?_,fun _ _ h => h,?_⟩
  · exact (by decide : ∀ i j : Fin 7, (singleSite 0) i=(singleSite 0) j → i=j)
  · intro i j ne
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact (ne rfl).elim
theorem embed_y (parent : Nat) (t : Triple) :
    Embeds (graph (extensions false parent 0 t.y.val 0)) (ambient parent t) := by
  change @Embeds 7 9 (graph (extensions false parent 0 t.y.val 0)) (ambient parent t)
  refine ⟨singleSite 1,id,?_,fun _ _ h => h,?_⟩
  · exact (by decide : ∀ i j : Fin 7, (singleSite 1) i=(singleSite 1) j → i=j)
  · intro i j ne
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact (ne rfl).elim
theorem embed_z (parent : Nat) (t : Triple) :
    Embeds (graph (extensions false parent 0 t.z.val 0)) (ambient parent t) := by
  change @Embeds 7 9 (graph (extensions false parent 0 t.z.val 0)) (ambient parent t)
  refine ⟨singleSite 2,id,?_,fun _ _ h => h,?_⟩
  · exact (by decide : ∀ i j : Fin 7, (singleSite 2) i=(singleSite 2) j → i=j)
  · intro i j ne
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact (ne rfl).elim
theorem embed_xy (parent : Nat) (t : Triple) :
    Embeds (graph (extensions true parent t.x.val t.y.val t.xy)) (ambient parent t) := by
  change @Embeds 8 9 (graph (extensions true parent t.x.val t.y.val t.xy)) (ambient parent t)
  refine ⟨pairSite 0 1,id,?_,fun _ _ h => h,?_⟩
  · exact (by decide : ∀ i j : Fin 8, (pairSite 0 1) i=(pairSite 0 1) j → i=j)
  · intro i j ne
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact (ne rfl).elim
theorem embed_xz (parent : Nat) (t : Triple) :
    Embeds (graph (extensions true parent t.x.val t.z.val t.xz)) (ambient parent t) := by
  change @Embeds 8 9 (graph (extensions true parent t.x.val t.z.val t.xz)) (ambient parent t)
  refine ⟨pairSite 0 2,id,?_,fun _ _ h => h,?_⟩
  · exact (by decide : ∀ i j : Fin 8, (pairSite 0 2) i=(pairSite 0 2) j → i=j)
  · intro i j ne
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact (ne rfl).elim
theorem embed_yz (parent : Nat) (t : Triple) :
    Embeds (graph (extensions true parent t.y.val t.z.val t.yz)) (ambient parent t) := by
  change @Embeds 8 9 (graph (extensions true parent t.y.val t.z.val t.yz)) (ambient parent t)
  refine ⟨pairSite 1 2,id,?_,fun _ _ h => h,?_⟩
  · exact (by decide : ∀ i j : Fin 8, (pairSite 1 2) i=(pairSite 1 2) j → i=j)
  · intro i j ne
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact (ne rfl).elim
@[expose] def Classified (G : Graph 9) : Prop :=
  ∃ j : Id, (excluded j=true ∨ (kept j=true ∧ sites j=9)) ∧ Embeds (model (sites j) (codes j)) G
theorem of_forbidden {G : Graph 9} (h : Forbidden G) : Classified G := by
  obtain ⟨j,ex,sub⟩ := h
  exact ⟨j,Or.inl ex,sub⟩
theorem classify (parent : Nat) (profiles : List Profile) (adjacency : Adjacency) (words : List Nat)
    (singles : ∀ y : Profile, y∈profiles ∨ Forbidden (graph (extensions false parent 0 y.val 0)))
    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x∈profiles → y∈profiles →
      ⟨y,c⟩∈adjacency x ∨ Forbidden (graph (extensions true parent x.val y.val c)))
    (valid : TriangleJoin.verifyList (TriangleOutcomes.check parent excluded)
      (triangles profiles adjacency) words=true) (t : Triple) : Classified (ambient parent t) := by
  rcases singles t.x with x | bad
  case inr => exact of_forbidden (lift_forbidden bad (embed_x parent t))
  rcases singles t.y with y | bad
  case inr => exact of_forbidden (lift_forbidden bad (embed_y parent t))
  rcases singles t.z with z | bad
  case inr => exact of_forbidden (lift_forbidden bad (embed_z parent t))
  rcases pairs t.x t.y t.xy x y with xy | bad
  case inr => exact of_forbidden (lift_forbidden bad (embed_xy parent t))
  rcases pairs t.x t.z t.xz x z with xz | bad
  case inr => exact of_forbidden (lift_forbidden bad (embed_xz parent t))
  rcases pairs t.y t.z t.yz y z with yz | bad
  case inr => exact of_forbidden (lift_forbidden bad (embed_yz parent t))
  obtain ⟨w,kind,verified⟩ := TriangleOutcomes.classify profiles adjacency parent excluded words
    valid t x ⟨xy,xz,yz⟩
  exact ⟨_,kind,embeds_of_full verified⟩
end Erdos132.Coverage.ProjectionFinish
#print axioms Erdos132.Coverage.ProjectionFinish.classify
