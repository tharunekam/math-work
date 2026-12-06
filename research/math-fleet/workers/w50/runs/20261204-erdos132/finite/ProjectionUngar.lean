import ProjectionHalfDirections
import ProjectionPeriodicTrace
import ProjectionCyclicPacking
import ProjectionLevelTurn

namespace Erdos132.LatticeDirections
open Finset
open Erdos132.ProjectionSweepCoordinates
open Erdos132.ProjectionSweepCut
open Erdos132.ProjectionSweepSchedule
open scoped Classical

/-- The full number of sites is a lower bound on signed directions when the cardinality is even. -/
theorem even_card_le_signed_directions {α : Type*} (A : Finset α) (site : α → ℤ × ℤ)
    (injective : Set.InjOn site (A : Set α)) {p q r : α} (hp : p∈A) (hq : q∈A) (hr : r∈A)
    (pq : p≠q) (pr : p≠r) (different : slope (site p-site q)≠slope (site p-site r)) :
    ∀ m : ℕ, A.card = 2*m → 2*m ≤ (dirs A site).card := by
  intro m even
  classical
  obtain ⟨k,separate⟩ := separating_abscissa A site injective
  let U := fun x => abscissa k (site x)
  let V := fun x => ordinate (site x)
  let E := eventTimes A U V
  let D := E.card
  have many : 1 < A.card := one_lt_card.mpr ⟨p,hp,q,hq,pq⟩
  have moving : 0 < D := card_pos.mpr ⟨meeting U V p q,mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,pq⟩,rfl⟩⟩
  have positive : 0 < m := by omega
  have half : 2*m ≤ A.card := by omega
  have inner : m < A.card := by omega
  have actual : D=(dirs A site).card := events_card A site k separate
  obtain ⟨S⟩ := exists_schedule E
  obtain ⟨P,regular,opposite,seam⟩ := ranked_trace_oriented separate S moving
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
  have single (i : ℕ) (bound : i < D) : 2*transition P m i ≤ D := by
    by_cases empty : transition P m i=0
    · omega
    have nonempty : (exits (P i) (P (i+1)) m).Nonempty := card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨b,F,size,line⟩ := double_depth_witness (P i) (P (i+1)) (key i)
      (sorted i bound).1 (sorted i bound).2 m (card_pos.mpr nonempty)
    let t := S.boundary (i+1)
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
    rw [card_map,size,←actual] at bound'
    exact bound'
  rw [←actual]
  have mass := cut_mass P inner D (opposite m half)
  have double := Erdos132.ProjectionSweep.cyclic_packing D (transition P m) single
    (fun _ _ ij hj pi pj => Erdos132.ProjectionCutGaps.separation P key sorted unique positive half ij hj pi pj)
    (fun _ _ ij hj pi pj => Erdos132.ProjectionPeriodicTrace.return_gap P key seam even positive sorted unique ij hj pi pj)
  omega

/-- Monotonicity of the actual signed slope palette under deletion of sites. -/
theorem slope_palette_subset {α : Type*} {A B : Finset α} (site : α → ℤ × ℤ) (sub : A ⊆ B) :
    dirs A site ⊆ dirs B site := by
  intro z hz
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,rfl⟩

/-- Ungar's bound for a finite noncollinear integer configuration. An odd set
larger than three contains an even subset of size n−1 with its noncollinear
triple preserved. Three sites already determine two different directions. -/
theorem twice_half_card_le_signed_directions {α : Type*} (A : Finset α) (site : α → ℤ × ℤ)
    (injective : Set.InjOn site (A : Set α)) {p q r : α} (hp : p∈A) (hq : q∈A) (hr : r∈A)
    (pq : p≠q) (pr : p≠r) (different : slope (site p-site q)≠slope (site p-site r)) :
    2*(A.card/2) ≤ (dirs A site).card := by
  classical
  by_cases even : A.card=2*(A.card/2)
  · exact even_card_le_signed_directions A site injective hp hq hr pq pr different _ even
  by_cases small : A.card ≤ 3
  · have a : slope (site p-site q) ∈ dirs A site := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,pq⟩,rfl⟩
    have b : slope (site p-site r) ∈ dirs A site := mem_image.mpr ⟨(p,r),mem_offDiag.mpr ⟨hp,hr,pr⟩,rfl⟩
    have two := one_lt_card.mpr ⟨_,a,_,b,different⟩
    omega
  let T : Finset α := {p,q,r}
  have size : T.card ≤ 3 := by
    have qbound := card_insert_le q ({r} : Finset α)
    have pbound := card_insert_le p (insert q ({r} : Finset α))
    exact le_trans pbound (by simp only [card_singleton] at qbound; omega)
  obtain ⟨x,hx,out⟩ : ∃ x∈A,x∉T := by
    by_contra! all
    have sub : A ⊆ T := all
    have count := card_le_card sub
    omega
  have xp : p≠x := fun eq => out (eq ▸ (show p∈T by simp [T]))
  have xq : q≠x := fun eq => out (eq ▸ (show q∈T by simp [T]))
  have xr : r≠x := fun eq => out (eq ▸ (show r∈T by simp [T]))
  have sub := erase_subset x A
  have bound := even_card_le_signed_directions (A.erase x) site (fun _ hy _ hz e => injective (sub hy) (sub hz) e)
    (mem_erase.mpr ⟨xp,hp⟩) (mem_erase.mpr ⟨xq,hq⟩) (mem_erase.mpr ⟨xr,hr⟩) pq pr different
    (A.card/2) (by rw [card_erase_of_mem hx]; omega)
  exact bound.trans (card_le_card (slope_palette_subset site sub))

end Erdos132.LatticeDirections

#print axioms Erdos132.LatticeDirections.even_card_le_signed_directions
#print axioms Erdos132.LatticeDirections.twice_half_card_le_signed_directions
