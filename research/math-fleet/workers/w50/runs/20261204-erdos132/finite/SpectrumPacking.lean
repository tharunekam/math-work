import PackedTriangle
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.SpectrumPacking

open Finset
open Erdos132.PackedTriangle (Edge packLabels packLabels_bound colour_packLabels)
open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.ExtensionCensus (Plane)
open scoped Classical

private noncomputable def enumeration {α : Type*} (A : Finset α) {n : ℕ} (e : A ≃ Fin n) :
    Fin n ↪ α :=
  ⟨fun i => (e.symm i).val,fun i j h => e.symm.injective (Subtype.ext h)⟩

private theorem enumeration_range {α : Type*} (A : Finset α) {n : ℕ} (e : A ≃ Fin n) :
    univ.map (enumeration A e) = A := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e.symm i).property
  · intro hx
    let point : A := ⟨x,hx⟩
    refine mem_map.mpr ⟨e point,mem_univ _,?_⟩
    change (e.symm (e point)).val = x
    simp [point]

/-- Both enumerations have exact images. The physical palette consists precisely
of the distances realized between distinct sites of A. -/
structure Presentation (A : Finset Plane) where
  count : ℕ
  count_le : count ≤ 7
  site : Vertex ↪ Plane
  site_range : univ.map site = A
  length : Fin count ↪ ℝ
  length_range : univ.map length = A.offDiag.image (fun p => dist p.1 p.2)
  label : Edge → Fin count
  measured : ∀ e : Edge, dist (site e.val.1) (site e.val.2) = length (label e)

/-- No chosen indexing or colour assignment is necessary to produce a
presentation of an unlabelled thirteen-point set with at most seven distances. -/
theorem exists_presentation {A : Finset Plane} (size : A.card = 13)
    (small : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 7) :
    Nonempty (Presentation A) := by
  classical
  let sites : A ≃ Fin 13 := Finset.equivFinOfCardEq size
  let f := enumeration A sites
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let order : D ≃ Fin D.card := D.equivFin
  let lengths := enumeration D order
  have live (i : Vertex) : f i ∈ A := (sites.symm i).property
  have seen (e : Edge) : dist (f e.val.1) (f e.val.2) ∈ D := by
    apply mem_image.mpr
    exact ⟨(f e.val.1,f e.val.2),mem_offDiag.mpr
      ⟨live _,live _,fun same => e.property.ne (f.injective same)⟩,rfl⟩
  let value (e : Edge) : D := ⟨dist (f e.val.1) (f e.val.2),seen e⟩
  refine ⟨⟨D.card,small,f,enumeration_range A sites,lengths,enumeration_range D order,
    fun e => order (value e),?_⟩⟩
  intro e
  exact (congrArg Subtype.val (order.symm_apply_apply (value e))).symm

def Presentation.word {A : Finset Plane} (p : Presentation A) : ℕ :=
  packLabels (p.count_le.trans (by decide : 7 ≤ 8)) p.label

theorem Presentation.word_bound {A : Finset Plane} (p : Presentation A) :
    p.word < 8^78 := packLabels_bound _ _

theorem Presentation.measurements {A : Finset Plane} (p : Presentation A) :
    ∀ i j : Vertex, i < j → ∃ c : Fin p.count,
      colour p.word i j = c.val ∧ dist (p.site i) (p.site j) = p.length c :=
  Erdos132.PackedTriangle.measurements_of_assignment _ _ _ _ p.measured

theorem Presentation.palette_size {A : Finset Plane} (p : Presentation A) :
    p.count = (A.offDiag.image (fun e => dist e.1 e.2)).card := by
  simpa only [card_map,card_univ,Fintype.card_fin] using congrArg Finset.card p.length_range

/-- Every palette label occurs in the recovered word. -/
theorem Presentation.all_labels {A : Finset Plane} (p : Presentation A) (c : Fin p.count) :
    ∃ i j : Vertex, i < j ∧ colour p.word i j = c.val := by
  classical
  have listed : p.length c ∈ univ.map p.length := mem_map.mpr ⟨c,mem_univ _,rfl⟩
  rw [p.length_range] at listed
  obtain ⟨⟨x,y⟩,off,distance⟩ := mem_image.mp listed
  obtain ⟨xs,ys,distinct⟩ := mem_offDiag.mp off
  rw [←p.site_range] at xs ys
  obtain ⟨i,_,rfl⟩ := mem_map.mp xs
  obtain ⟨j,_,rfl⟩ := mem_map.mp ys
  change dist (p.site i) (p.site j) = p.length c at distance
  have ne : i ≠ j := fun eq => distinct (congrArg p.site eq)
  have ordered (u v : Vertex) (lt : u < v) (eq : dist (p.site u) (p.site v) = p.length c) :
      colour p.word u v = c.val := by
    obtain ⟨b,tag,metric⟩ := p.measurements u v lt
    exact tag.trans (congrArg Fin.val (p.length.injective (metric.symm.trans eq)))
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨i,j,lt,ordered i j lt distance⟩
  · exact ⟨j,i,lt,ordered j i lt ((dist_comm _ _).trans distance)⟩

end Erdos132.SpectrumPacking
#print axioms Erdos132.SpectrumPacking.exists_presentation
#print axioms Erdos132.SpectrumPacking.Presentation.word_bound
#print axioms Erdos132.SpectrumPacking.Presentation.measurements
#print axioms Erdos132.SpectrumPacking.Presentation.palette_size
#print axioms Erdos132.SpectrumPacking.Presentation.all_labels
