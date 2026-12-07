import NineCoreRealization
import NineLowerPage73
import NineQuartetPage73
import IntegralBindingPage24

namespace Erdos132.NineQuartetCensus.Physical73
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row507_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9144a48d330b26588c6e950b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row507.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower73.row507_checked
  have info : Erdos132.NineQuartetCensus.Binding73.geometry507.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry507.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry507.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding73.geometry507.circles=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry507.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry507.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding73.row507_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row507 Erdos132.IntegralProjection.Page24.model507 Erdos132.IntegralProjection.Page24.old507 Erdos132.IntegralAnchor.Page73.row507 Erdos132.NineQuartetCensus.Binding73.geometry507
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page24.row507_consistent (by decide)
    Erdos132.NineProjective.Page36.row507_checked Erdos132.IntegralProjection.Page24.row507_checked
    align Erdos132.NineQuartetCensus.Page73.row507 Erdos132.NineQuartetCensus.Binding73.labels507 geometry counts Erdos132.NineQuartetCensus.Page73.row507_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row507_three

theorem row509_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1d1050c512b0448ec14b90b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row509.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower73.row509_checked
  have info : Erdos132.NineQuartetCensus.Binding73.geometry509.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry509.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry509.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding73.geometry509.circles=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry509.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry509.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding73.row509_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row509 Erdos132.IntegralProjection.Page24.model509 Erdos132.IntegralProjection.Page24.old509 Erdos132.IntegralAnchor.Page73.row509 Erdos132.NineQuartetCensus.Binding73.geometry509
    ⟨1,3,270⟩ ⟨1,3,270⟩ _ Erdos132.IntegralReference.Page24.row509_consistent (by decide)
    Erdos132.NineProjective.Page36.row509_checked Erdos132.IntegralProjection.Page24.row509_checked
    align Erdos132.NineQuartetCensus.Page73.row509 Erdos132.NineQuartetCensus.Binding73.labels509 geometry counts Erdos132.NineQuartetCensus.Page73.row509_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row509_three

theorem row510_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x502080420880480723813688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row510.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower73.row510_checked
  have info : Erdos132.NineQuartetCensus.Binding73.geometry510.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry510.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry510.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding73.geometry510.circles=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry510.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry510.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding73.row510_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row510 Erdos132.IntegralProjection.Page24.model510 Erdos132.IntegralProjection.Page24.old510 Erdos132.IntegralAnchor.Page73.row510 Erdos132.NineQuartetCensus.Binding73.geometry510
    ⟨1,2,540⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page24.row510_consistent (by decide)
    Erdos132.NineProjective.Page36.row510_checked Erdos132.IntegralProjection.Page24.row510_checked
    align Erdos132.NineQuartetCensus.Page73.row510 Erdos132.NineQuartetCensus.Binding73.labels510 geometry counts Erdos132.NineQuartetCensus.Page73.row510_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row510_three

theorem row512_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9244209205006e282469d113688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row512.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower73.row512_checked
  have info : Erdos132.NineQuartetCensus.Binding73.geometry512.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry512.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry512.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding73.geometry512.circles=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry512.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry512.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding73.row512_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row512 Erdos132.IntegralProjection.Page24.model512 Erdos132.IntegralProjection.Page24.old512 Erdos132.IntegralAnchor.Page73.row512 Erdos132.NineQuartetCensus.Binding73.geometry512
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page24.row512_consistent (by decide)
    Erdos132.NineProjective.Page36.row512_checked Erdos132.IntegralProjection.Page24.row512_checked
    align Erdos132.NineQuartetCensus.Page73.row512 Erdos132.NineQuartetCensus.Binding73.labels512 geometry counts Erdos132.NineQuartetCensus.Page73.row512_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row512_three

theorem row513_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x76ab6aaec52caac12a6cab13688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row513.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower73.row513_checked
  have info : Erdos132.NineQuartetCensus.Binding73.geometry513.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry513.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry513.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding73.geometry513.circles=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry513.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding73.geometry513.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding73.row513_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row513 Erdos132.IntegralProjection.Page24.model513 Erdos132.IntegralProjection.Page24.old513 Erdos132.IntegralAnchor.Page73.row513 Erdos132.NineQuartetCensus.Binding73.geometry513
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page24.row513_consistent (by decide)
    Erdos132.NineProjective.Page36.row513_checked Erdos132.IntegralProjection.Page24.row513_checked
    align Erdos132.NineQuartetCensus.Page73.row513 Erdos132.NineQuartetCensus.Binding73.labels513 geometry counts Erdos132.NineQuartetCensus.Page73.row513_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row513_three

end Erdos132.NineQuartetCensus.Physical73
