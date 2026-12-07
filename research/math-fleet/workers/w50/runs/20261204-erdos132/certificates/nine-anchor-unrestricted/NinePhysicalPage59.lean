import NineCoreRealization
import NineLowerPage59
import NineQuartetPage59
import IntegralBindingPage19

namespace Erdos132.NineQuartetCensus.Physical59
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row412_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db4daa9b55a6e8a85744a20688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row412.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower59.row412_checked
  have info : Erdos132.NineQuartetCensus.Binding59.geometry412.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry412.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry412.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding59.geometry412.circles=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry412.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry412.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding59.row412_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row412 Erdos132.IntegralProjection.Page19.model412 Erdos132.IntegralProjection.Page19.old412 Erdos132.IntegralAnchor.Page59.row412 Erdos132.NineQuartetCensus.Binding59.geometry412
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page19.row412_consistent (by decide)
    Erdos132.NineProjective.Page29.row412_checked Erdos132.IntegralProjection.Page19.row412_checked
    align Erdos132.NineQuartetCensus.Page59.row412 Erdos132.NineQuartetCensus.Binding59.labels412 geometry counts Erdos132.NineQuartetCensus.Page59.row412_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row412_three

theorem row413_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6bb6d66ba4b225019a22060688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row413.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower59.row413_checked
  have info : Erdos132.NineQuartetCensus.Binding59.geometry413.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry413.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry413.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding59.geometry413.circles=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry413.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry413.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding59.row413_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row413 Erdos132.IntegralProjection.Page19.model413 Erdos132.IntegralProjection.Page19.old413 Erdos132.IntegralAnchor.Page59.row413 Erdos132.NineQuartetCensus.Binding59.geometry413
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page19.row413_consistent (by decide)
    Erdos132.NineProjective.Page29.row413_checked Erdos132.IntegralProjection.Page19.row413_checked
    align Erdos132.NineQuartetCensus.Page59.row413 Erdos132.NineQuartetCensus.Binding59.labels413 geometry counts Erdos132.NineQuartetCensus.Page59.row413_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row413_three

theorem row414_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db6632597042c4201aa3060688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row414.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower59.row414_checked
  have info : Erdos132.NineQuartetCensus.Binding59.geometry414.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry414.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry414.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding59.geometry414.circles=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry414.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry414.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding59.row414_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row414 Erdos132.IntegralProjection.Page19.model414 Erdos132.IntegralProjection.Page19.old414 Erdos132.IntegralAnchor.Page59.row414 Erdos132.NineQuartetCensus.Binding59.geometry414
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page19.row414_consistent (by decide)
    Erdos132.NineProjective.Page29.row414_checked Erdos132.IntegralProjection.Page19.row414_checked
    align Erdos132.NineQuartetCensus.Page59.row414 Erdos132.NineQuartetCensus.Binding59.labels414 geometry counts Erdos132.NineQuartetCensus.Page59.row414_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row414_three

theorem row415_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6a48c48a26c41596e80620a0688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row415.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower59.row415_checked
  have info : Erdos132.NineQuartetCensus.Binding59.geometry415.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry415.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry415.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding59.geometry415.circles=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry415.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry415.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding59.row415_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row415 Erdos132.IntegralProjection.Page19.model415 Erdos132.IntegralProjection.Page19.old415 Erdos132.IntegralAnchor.Page59.row415 Erdos132.NineQuartetCensus.Binding59.geometry415
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page19.row415_consistent (by decide)
    Erdos132.NineProjective.Page29.row415_checked Erdos132.IntegralProjection.Page19.row415_checked
    align Erdos132.NineQuartetCensus.Page59.row415 Erdos132.NineQuartetCensus.Binding59.labels415 geometry counts Erdos132.NineQuartetCensus.Page59.row415_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row415_three

theorem row416_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x924aa2b14ac54e26eb063560688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row416.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower59.row416_checked
  have info : Erdos132.NineQuartetCensus.Binding59.geometry416.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry416.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry416.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding59.geometry416.circles=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry416.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding59.geometry416.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding59.row416_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row416 Erdos132.IntegralProjection.Page19.model416 Erdos132.IntegralProjection.Page19.old416 Erdos132.IntegralAnchor.Page59.row416 Erdos132.NineQuartetCensus.Binding59.geometry416
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page19.row416_consistent (by decide)
    Erdos132.NineProjective.Page29.row416_checked Erdos132.IntegralProjection.Page19.row416_checked
    align Erdos132.NineQuartetCensus.Page59.row416 Erdos132.NineQuartetCensus.Binding59.labels416 geometry counts Erdos132.NineQuartetCensus.Page59.row416_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row416_three

end Erdos132.NineQuartetCensus.Physical59
