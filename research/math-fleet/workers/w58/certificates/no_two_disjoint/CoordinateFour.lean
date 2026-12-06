import CoordinatePrisms
import FourFacetGeometry

/-! The four-cube common-axis certificate applied to the coordinate
faces of an actual graph. This interface can be used inside any finite
cube by taking a coordinate restriction. -/

namespace MathFleet.W58.CoordinateFour

open FaceLocalization CoordinateFaceGraph NoTwoIncidenceCNF DualPrismGraph DualPrismCertificate

def cell (f : Fin 24) : Face (Fin 4) := fun i =>
  let t := dual f
  if i.val = t.1/2 then some (t.1%2 == 1)
  else if i.val = t.2/2 then some (t.2%2 == 1) else none

noncomputable def chosen (H : SimpleGraph (Vertex (Fin 4))) (f : Fin 24) : Bool := by
  classical
  exact decide (Empty H (cell f))

private theorem chosen_iff (H : SimpleGraph (Vertex (Fin 4))) (f : Fin 24) :
    chosen H f = true ↔ Empty H (cell f) := by classical; simp [chosen]

def axis (u : Fin 8) (j : Fin 3) : Fin 4 :=
  ⟨(DualPrismStars.freeAxes u)[j.val]! % 4, Nat.mod_lt _ (by decide)⟩

def back (u : Fin 8) (i : Fin 4) : Fin 3 :=
  ⟨(DualPrismStars.freeAxes u).idxOf i.val % 3,Nat.mod_lt _ (by decide)⟩

private theorem axis_geometry :
    (∀ (u : Fin 8) (i j : Fin 3), axis u i = axis u j → i = j) ∧
    (∀ (u : Fin 8) (j : Fin 3), (axis u j).val ≠ u.val/2 ∧ back u (axis u j) = j) ∧
    (∀ (u : Fin 8) (i : Fin 4), i.val ≠ u.val/2 → axis u (back u i) = i) := by
  decide +kernel

def frame (u : Fin 8) : Frame (Fin 3) (Fin 4) :=
  ⟨⟨axis u,fun _ _ h => axis_geometry.1 u _ _ h⟩,fun _ => u.val%2 == 1⟩

def send (u : Fin 8) (f : Face (Fin 3)) : Face (Fin 4) := fun i =>
  if i.val = u.val/2 then some (u.val%2 == 1) else f (back u i)

private theorem frame_eq (u : Fin 8) (f : Face (Fin 3)) : (frame u).cell f = send u f := by
  funext i
  by_cases h : i.val = u.val/2
  · have hn : ¬ ∃ j, (frame u).axis j = i := by
      rintro ⟨j,he⟩
      exact (axis_geometry.2.1 u j).1 ((congrArg Fin.val he).trans h)
    simp only [Frame.cell_fixed _ _ hn,send,if_pos h,frame]
  · have he : (frame u).axis (back u i) = i := axis_geometry.2.2 u i h
    calc
      (frame u).cell f i = (frame u).cell f ((frame u).axis (back u i)) := congrArg _ he.symm
      _ = f (back u i) := Frame.cell_axis _ _ _
      _ = send u f i := by simp [send,h]

def edge (e : Fin 32) : Vertex (Fin 4) × Fin 4 :=
  let p := DualPrismMask.base e
  (vertex 4 p.1,⟨p.2%4,Nat.mod_lt _ (by decide)⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem table :
    (∀ k : Fin 24, (moving (cell k)).card = 2) ∧
    (∀ f : Face (Fin 4), (moving f).card = 2 → ∃ k : Fin 24, cell k = f) ∧
    (∀ k l : Fin 24, cell k = cell l → k = l) ∧
    (∀ (k : Fin 24) (i : Fin 4), movesIn i.val (dual k) = true → cell k i = none) ∧
    (∀ (k : Fin 24) (x : Fin 16), (fixedAt x.val (dual k).1 && fixedAt x.val (dual k).2) = true →
      Through (cell k) (vertex 4 x.val)) ∧
    (∀ (f : Fin 24) (e : Fin 32), FourFacetGeometry.onBoundary f e = true ↔
      Through (cell f) (edge e).1 ∧ cell f (edge e).2 = none) ∧
    (∀ (v : Vertex (Fin 4)) (i : Fin 4), v i = false → ∃ e : Fin 32, edge e = (v,i)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem facet_table :
    (∀ (u : Fin 8) (j : Fin 6), send u (CoordinateThree.cell j) = cell (DualPrismStars.facetFace u j)) ∧
    (∀ (u : Fin 8) (i j : Fin 6), DualPrismStars.facetFace u i = DualPrismStars.facetFace u j → i=j) ∧
    (∀ (u : Fin 8) (j : Fin 6), meets u.val (dual (DualPrismStars.facetFace u j)) = true) ∧
    (∀ (u : Fin 8) (k : Fin 24), meets u.val (dual k) = true → ∃ j : Fin 6, DualPrismStars.facetFace u j = k) ∧
    (∀ j : Fin 6, (moving (CoordinateThree.cell j)).card = 2) ∧
    (∀ f : Face (Fin 3), (moving f).card = 2 → ∃ j : Fin 6, CoordinateThree.cell j = f) ∧
    (∀ i j : Fin 6, CoordinateThree.cell i = CoordinateThree.cell j → i=j) := by
  decide +kernel

private theorem even_star (H : SimpleGraph (Vertex (Fin 4))) (ha : AllowedSquares H)
    (u : Fin 8) : Even (FourFacetGeometry.star (chosen H) u).card := by
  classical
  let G := (frame u).graph H
  let labels := Finset.univ.filter fun j : Fin 6 => CoordinateThree.cell j ∈ family G
  let e : Fin 6 ↪ Face (Fin 3) := ⟨CoordinateThree.cell,fun _ _ hh => facet_table.2.2.2.2.2.2 _ _ hh⟩
  let t : Fin 6 ↪ Fin 24 := ⟨DualPrismStars.facetFace u,fun _ _ hh => facet_table.2.1 u _ _ hh⟩
  have input : labels.map e = family G := by
    ext f
    constructor
    · intro hf
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hf
      exact he ▸ (Finset.mem_filter.mp hj).2
    · intro hf
      obtain ⟨j,he⟩ := facet_table.2.2.2.2.2.1 f ((mem_family G f).mp hf).1
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hf⟩,he⟩
  have hlabel (j : Fin 6) :
      CoordinateThree.cell j ∈ family G ↔ chosen H (t j) = true := by
    change CoordinateThree.cell j ∈ family ((frame u).graph H) ↔ _
    rw [(frame u).family_iff, frame_eq,facet_table.1, mem_family,chosen_iff,
      table.1]
    simp
  have output : labels.map t = FourFacetGeometry.star (chosen H) u := by
    ext k
    constructor
    · intro hk
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,facet_table.2.2.1 u j,
        (hlabel j).mp (Finset.mem_filter.mp hj).2⟩
    · intro hk
      obtain ⟨hm,hv⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨j,he⟩ := facet_table.2.2.2.1 u k hm
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(hlabel j).mpr (he.symm ▸ hv)⟩,he⟩
  have h := CoordinateThree.even_family G ((frame u).allowed H ha)
  rw [←input,Finset.card_map] at h
  rwa [←output,Finset.card_map]

theorem valid (H : SimpleGraph (Vertex (Fin 4))) (ha : AllowedSquares H)
    (hc : ∀ x, (incident (family H) x).card ≤ 2) : FourFacetGeometry.Valid (chosen H) := by
  classical
  constructor
  · exact even_star H ha
  · intro x
    apply le_trans (b := (incident (family H) (vertex 4 x.val)).card) _ (hc _)
    apply Finset.card_le_card_of_injOn cell
    · intro k hk
      obtain ⟨hbits,hk0⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨(mem_family H _).mpr ⟨table.1 k,(chosen_iff H k).mp hk0⟩,
        table.2.2.2.2.1 k x hbits⟩
    · exact (show Function.Injective cell from fun _ _ he => table.2.2.1 _ _ he).injOn
  · intro f he
    apply (chosen_iff H f).mpr
    apply (empty_iff_no_used H _).mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨v,i⟩ hm
    obtain ⟨hv,hi,hbit,haij⟩ := (mem_used H _ _ _).mp hm
    obtain ⟨e,hee⟩ := table.2.2.2.2.2.2 v i hbit
    have hv' : (edge e).1 = v := congrArg Prod.fst hee
    have hi' : (edge e).2 = i := congrArg Prod.snd hee
    subst v
    subst i
    obtain ⟨g,hg,hge⟩ := he e ((table.2.2.2.2.2.1 f e).mpr ⟨hv,hi⟩)
    obtain ⟨hv,hi⟩ := (table.2.2.2.2.2.1 g e).mp hge
    exact (chosen_iff H g).mp hg _ hv _ hi haij

theorem common_axis (H : SimpleGraph (Vertex (Fin 4))) (ha : AllowedSquares H)
    (hc : ∀ x, (incident (family H) x).card ≤ 2) :
    ∃ i : Fin 4, ∀ f ∈ family H, f i = none := by
  obtain ⟨i,hi⟩ := FourFacetGeometry.common_axis _ (valid H ha hc)
  refine ⟨i,?_⟩
  intro f hf
  obtain ⟨j,hj⟩ := table.2.1 f ((mem_family H f).mp hf).1
  subst f
  exact table.2.2.2.1 j i (hi j ((chosen_iff H j).mpr ((mem_family H _).mp hf).2))

#print axioms valid
#print axioms common_axis

end MathFleet.W58.CoordinateFour
