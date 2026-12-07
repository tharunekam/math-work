import NineCoreRealization
import NineLowerPage66
import NineQuartetPage66
import IntegralBindingPage22

namespace Erdos132.NineQuartetCensus.Physical66
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row457_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9248d988b8a4662a6368a68a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row457.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower66.row457_checked
  have info : Erdos132.NineQuartetCensus.Binding66.geometry457.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry457.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry457.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding66.geometry457.circles=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry457.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry457.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding66.row457_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row457 Erdos132.IntegralProjection.Page22.model457 Erdos132.IntegralProjection.Page22.old457 Erdos132.IntegralAnchor.Page66.row457 Erdos132.NineQuartetCensus.Binding66.geometry457
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page22.row457_consistent (by decide)
    Erdos132.NineProjective.Page33.row457_checked Erdos132.IntegralProjection.Page22.row457_checked
    align Erdos132.NineQuartetCensus.Page66.row457 Erdos132.NineQuartetCensus.Binding66.labels457 geometry counts Erdos132.NineQuartetCensus.Page66.row457_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row457_three

theorem row458_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x11941a0008c804ab1b44c68a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row458.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower66.row458_checked
  have info : Erdos132.NineQuartetCensus.Binding66.geometry458.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry458.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry458.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding66.geometry458.circles=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry458.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry458.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding66.row458_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row458 Erdos132.IntegralProjection.Page22.model458 Erdos132.IntegralProjection.Page22.old458 Erdos132.IntegralAnchor.Page66.row458 Erdos132.NineQuartetCensus.Binding66.geometry458
    ⟨1,2,6300⟩ ⟨1,2,6300⟩ _ Erdos132.IntegralReference.Page22.row458_consistent (by decide)
    Erdos132.NineProjective.Page33.row458_checked Erdos132.IntegralProjection.Page22.row458_checked
    align Erdos132.NineQuartetCensus.Page66.row458 Erdos132.NineQuartetCensus.Binding66.labels458 geometry counts Erdos132.NineQuartetCensus.Page66.row458_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row458_three

theorem row459_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x11811a04a0c004ab1b25468a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row459.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower66.row459_checked
  have info : Erdos132.NineQuartetCensus.Binding66.geometry459.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry459.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry459.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding66.geometry459.circles=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry459.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry459.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding66.row459_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row459 Erdos132.IntegralProjection.Page22.model459 Erdos132.IntegralProjection.Page22.old459 Erdos132.IntegralAnchor.Page66.row459 Erdos132.NineQuartetCensus.Binding66.geometry459
    ⟨1,2,1140⟩ ⟨1,2,1140⟩ _ Erdos132.IntegralReference.Page22.row459_consistent (by decide)
    Erdos132.NineProjective.Page33.row459_checked Erdos132.IntegralProjection.Page22.row459_checked
    align Erdos132.NineQuartetCensus.Page66.row459 Erdos132.NineQuartetCensus.Binding66.labels459 geometry counts Erdos132.NineQuartetCensus.Page66.row459_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row459_three

theorem row461_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da2900d02065d4456cb70a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row461.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower66.row461_checked
  have info : Erdos132.NineQuartetCensus.Binding66.geometry461.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry461.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry461.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding66.geometry461.circles=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry461.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry461.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding66.row461_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row461 Erdos132.IntegralProjection.Page22.model461 Erdos132.IntegralProjection.Page22.old461 Erdos132.IntegralAnchor.Page66.row461 Erdos132.NineQuartetCensus.Binding66.geometry461
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page22.row461_consistent (by decide)
    Erdos132.NineProjective.Page33.row461_checked Erdos132.IntegralProjection.Page22.row461_checked
    align Erdos132.NineQuartetCensus.Page66.row461 Erdos132.NineQuartetCensus.Binding66.labels461 geometry counts Erdos132.NineQuartetCensus.Page66.row461_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row461_three

theorem row462_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da69a01a89a2a4818aa812688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row462.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower66.row462_checked
  have info : Erdos132.NineQuartetCensus.Binding66.geometry462.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry462.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry462.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding66.geometry462.circles=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry462.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding66.geometry462.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding66.row462_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row462 Erdos132.IntegralProjection.Page22.model462 Erdos132.IntegralProjection.Page22.old462 Erdos132.IntegralAnchor.Page66.row462 Erdos132.NineQuartetCensus.Binding66.geometry462
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page22.row462_consistent (by decide)
    Erdos132.NineProjective.Page33.row462_checked Erdos132.IntegralProjection.Page22.row462_checked
    align Erdos132.NineQuartetCensus.Page66.row462 Erdos132.NineQuartetCensus.Binding66.labels462 geometry counts Erdos132.NineQuartetCensus.Page66.row462_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row462_three

end Erdos132.NineQuartetCensus.Physical66
