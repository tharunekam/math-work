import ProjectionCutGaps
import ProjectionSweepLines
import ProjectionSweepTrace

namespace Erdos132.LatticeDirections
open Finset
open Erdos132.ProjectionSweepCoordinates
open Erdos132.ProjectionSweepCut
open Erdos132.ProjectionSweepSchedule
open scoped Classical

/-- A noncollinear finite integer-site configuration determines at least half
its cardinality, rounded down, in distinct signed directions. The sweep uses
the ordinary finite event interval with its two extreme chambers. -/
theorem half_card_le_signed_directions {α : Type*} (A : Finset α) (site : α → ℤ × ℤ)
    (injective : Set.InjOn site (A : Set α)) {p q r : α} (hp : p∈A) (hq : q∈A) (hr : r∈A)
    (pq : p≠q) (pr : p≠r) (different : slope (site p-site q)≠slope (site p-site r)) :
    A.card/2 ≤ (dirs A site).card := by
  classical
  obtain ⟨k,separate⟩ := separating_abscissa A site injective
  let U := fun x => abscissa k (site x)
  let V := fun x => ordinate (site x)
  let E := eventTimes A U V
  let D := E.card
  let m := A.card/2
  have many : 1 < A.card := one_lt_card.mpr ⟨p,hp,q,hq,pq⟩
  have moving : 0 < D := card_pos.mpr ⟨meeting U V p q,mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,pq⟩,rfl⟩⟩
  have positive : 0 < m := by dsimp [m]; omega
  have half : 2*m ≤ A.card := by dsimp [m]; omega
  have inner : m < A.card := by omega
  have actual : D=(dirs A site).card := events_card A site k separate
  obtain ⟨S⟩ := exists_schedule E
  obtain ⟨P,regular,opposite⟩ := ranked_trace separate S moving
  let key (i : ℕ) (x : ↥A) := height U V (S.boundary (i+1)) x.val
  have sorted (i : ℕ) (bound : i < D) : Monotone (fun j => key i (P i j)) ∧
      Monotone (fun j => key i (P (i+1) j)) := neighboring_orders separate S P regular bound
  have unique (i j : ℕ) (hi : i < D) (hj : j < D) (ne : i≠j) (x y : ↥A)
      (it : key i x=key i y) (jt : key j x=key j y) : x=y := by
    have dt : S.boundary (i+1)≠S.boundary (j+1) := by
      rcases lt_or_gt_of_ne ne with l|g
      · exact (S.increasing _ _ (by omega) (show j+1 ≤ D+1 by omega)).ne
      · exact (S.increasing _ _ (by omega) (show i+1 ≤ D+1 by omega)).ne'
    exact Subtype.ext (intersection_unique separate x.property y.property dt it jt)
  have single (i : ℕ) (bound : i < D) : transition P m i ≤ D := by
    by_cases empty : transition P m i=0
    · omega
    have nonempty : (exits (P i) (P (i+1)) m).Nonempty := card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨b,line,_⟩ := common_key (sorted i bound).1 (sorted i bound).2 nonempty
    let t := S.boundary (i+1)
    let F := exits (P i) (P (i+1)) m
    let unwrap : ↥A ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
    have incl : F.map unwrap ⊆ A := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact a.property
    have onLine (x : α) (hx : x∈F.map unwrap) : height (abscissa k) ordinate t (site x)=b := by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact line a ha
    have outside := off_each_level injective hp hq hr pq pr different (originalDirection k t) (originalLevel t b)
    have bound' := sampled_level_le_dirs injective incl k t b onLine outside
    rw [card_map,←actual] at bound'
    exact bound'
  rw [←actual]
  exact half_le_events P inner D (opposite m half) single
    (fun i j ij hj pi pj => Erdos132.ProjectionCutGaps.separation P key sorted unique positive half ij hj pi pj)

end Erdos132.LatticeDirections

#print axioms Erdos132.LatticeDirections.half_card_le_signed_directions
