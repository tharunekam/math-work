import OrderedEdgeWitnesses
import SixPinClique
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.SixPinMeasurements

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity)

structure Chart (A : Finset Plane) where
  site : Fin 11 ↪ Plane
  inside : ∀i,site i∈A
  label : Fin 11 → Fin 11 → Fin 5
  value : Fin 5 → ℝ
  value_injective : Function.Injective value
  positive : ∀c,0<value c
  measured : ∀i j,i≠j → dist (site i) (site j)=value (label i j)

/-- Enumerating the actual upstream spectrum supplies the five hue values. -/
noncomputable def Chart.ofSites {A : Finset Plane} (p : Fin 11 ↪ Plane)
    (inside : ∀i,p i∈A) (five : (spectrum A).card=5) : Chart A := by
  classical
  let palette : ↥(spectrum A) ≃ Fin 5 := Finset.equivFinOfCardEq five
  have observed (i j : Fin 11) (ne : i≠j) : dist (p i) (p j)∈spectrum A :=
    mem_image.mpr ⟨(p i,p j),mem_offDiag.mpr ⟨inside i,inside j,p.injective.ne ne⟩,rfl⟩
  let color := fun i j=>if ne : i≠j then palette ⟨dist (p i) (p j),observed i j ne⟩ else 0
  refine ⟨p,inside,color,fun c=>(palette.symm c).val,
    Subtype.val_injective.comp palette.symm.injective,?_,?_⟩
  · intro c
    obtain ⟨⟨x,y⟩,h,eq⟩:=mem_image.mp (palette.symm c).property
    exact eq ▸ dist_pos.mpr (mem_offDiag.mp h).2.2
  · intro i j ne
    simp only [color,dif_pos ne,Equiv.symm_apply_apply]

def Chart.reindex {A : Finset Plane} (q : Chart A)
    (sites : Equiv.Perm (Fin 11)) (colors : Equiv.Perm (Fin 5)) : Chart A where
  site := sites.toEmbedding.trans q.site
  inside := fun i=>q.inside (sites i)
  label := fun i j=>colors (q.label (sites i) (sites j))
  value := q.value ∘ colors.symm
  value_injective := q.value_injective.comp colors.symm.injective
  positive := fun c=>q.positive (colors.symm c)
  measured := by
    intro i j ne
    change dist (q.site (sites i)) (q.site (sites j))=q.value (colors.symm (colors _))
    rw [colors.symm_apply_apply]
    exact q.measured _ _ (sites.injective.ne ne)

/-- The census first lists the fifteen pin-pin edges, then the thirty spokes
in star order, then the ten pairs between extra sites in upper-endpoint order. -/
def allEdges : List (Fin 11 × Fin 11) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),
   (0,6),(1,6),(2,6),(3,6),(4,6),(5,6),
   (0,7),(1,7),(2,7),(3,7),(4,7),(5,7),
   (0,8),(1,8),(2,8),(3,8),(4,8),(5,8),
   (0,9),(1,9),(2,9),(3,9),(4,9),(5,9),
   (0,10),(1,10),(2,10),(3,10),(4,10),(5,10),
   (6,7),(6,8),(7,8),(6,9),(7,9),(8,9),(6,10),(7,10),(8,10),(9,10)]

theorem distinct_edges : allEdges.Nodup := by decide
set_option maxRecDepth 200000 in
theorem increasing_edges : ∀e∈allEdges,e.1<e.2 := by decide
theorem covers_edges : ∀ i j : Fin 11,i<j → (i,j)∈allEdges := by decide

/-- A repeated label in any list of distinct forward chart edges gives at
least that many unordered Euclidean pairs in the original upstream sense. -/
theorem Chart.count_le {A : Finset Plane} (q : Chart A)
    (edges : List (Fin 11 × Fin 11)) (distinct : edges.Nodup)
    (forward : ∀ e∈edges,e.1<e.2) (c : Fin 5) :
    ((edges.map fun e=>q.label e.1 e.2).count c)≤pairMultiplicity A (q.value c) := by
  classical
  let hit := edges.filter (fun e=>q.label e.1 e.2==c)
  have eq : ((edges.map fun e=>q.label e.1 e.2).count c)=hit.length := by
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    rfl
  have freq:=Erdos132.OrderedEdgeWitnesses.card_le_multiplicity A q.site q.site.injective q.inside
    hit.toFinset (q.value c) (by
      intro e he
      exact forward e (List.mem_filter.mp (List.mem_toFinset.mp he)).1) (by
      intro e he
      have cut:=List.mem_filter.mp (List.mem_toFinset.mp he)
      exact (q.measured _ _ (ne_of_lt (forward e cut.1))).trans (congrArg q.value (beq_iff_eq.mp cut.2)))
  rw [List.toFinset_card_of_nodup (distinct.filter _)] at freq
  exact le_trans (le_of_eq eq) freq

theorem Chart.no_heavy {A : Finset Plane} (q : Chart A) (cap : ∀d,pairMultiplicity A d≤13) :
    ∀ c : Fin 5,((allEdges.map fun e=>q.label e.1 e.2).count c)≤13 :=
  fun c=>(q.count_le allEdges distinct_edges increasing_edges c).trans (cap _)

/-- If every seven-point subset contains all five distances, every one of the
five labels appears on an increasing pair in each seven-site chart selection. -/
theorem Chart.seven_hits {A : Finset Plane} (q : Chart A)
    (allSeven : ∀ B⊆A,B.card=7 → 5≤(spectrum B).card)
    (s : Finset (Fin 11)) (seven : s.card=7) (c : Fin 5) :
    ∃ i∈s,∃ j∈s,i<j ∧ q.label i j=c := by
  classical
  by_contra absent
  let B:=s.map q.site
  have contained : B⊆A := by
    intro p hp
    obtain ⟨i,_,rfl⟩:=mem_map.mp hp
    exact q.inside i
  have big:=allSeven B contained (by simpa [B] using seven)
  have observed {i j : Fin 11} (hi : i∈s) (hj : j∈s) (lt : i<j) :
      q.label i j∈(univ.erase c : Finset (Fin 5)) := by
    exact mem_erase.mpr ⟨fun eq=>absent ⟨i,hi,j,hj,lt,eq⟩,mem_univ _⟩
  have incl : spectrum B ⊆ (univ.erase c).image q.value := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp hxy
    obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
    obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
    have ij : i≠j := fun h=>ne (congrArg q.site h)
    rcases lt_or_gt_of_ne ij with lt|gt
    · exact mem_image.mpr ⟨_,observed hi hj lt,(q.measured i j (ne_of_lt lt)).symm⟩
    · exact mem_image.mpr ⟨_,observed hj hi gt,
        (q.measured j i (ne_of_lt gt)).symm.trans (dist_comm _ _)⟩
  have upper := (card_le_card incl).trans card_image_le
  have few : (univ.erase c : Finset (Fin 5)).card=4 := by
    rw [card_erase_of_mem (mem_univ c)]
    decide
  omega

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.Chart.ofSites
#print axioms Erdos132.SixPinMeasurements.Chart.reindex
#print axioms Erdos132.SixPinMeasurements.distinct_edges
#print axioms Erdos132.SixPinMeasurements.increasing_edges
#print axioms Erdos132.SixPinMeasurements.covers_edges
#print axioms Erdos132.SixPinMeasurements.Chart.count_le
#print axioms Erdos132.SixPinMeasurements.Chart.no_heavy
#print axioms Erdos132.SixPinMeasurements.Chart.seven_hits
