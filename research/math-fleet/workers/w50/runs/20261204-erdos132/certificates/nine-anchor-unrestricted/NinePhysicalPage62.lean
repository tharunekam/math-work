import NineCoreRealization
import NineLowerPage62
import NineQuartetPage62
import IntegralBindingPage20

namespace Erdos132.NineQuartetCensus.Physical62
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row429_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x2240b1a81b8840a14dc889688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row429.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower62.row429_checked
  have info : Erdos132.NineQuartetCensus.Binding62.geometry429.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry429.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry429.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding62.geometry429.circles=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry429.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry429.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding62.row429_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row429 Erdos132.IntegralProjection.Page20.model429 Erdos132.IntegralProjection.Page20.old429 Erdos132.IntegralAnchor.Page62.row429 Erdos132.NineQuartetCensus.Binding62.geometry429
    ⟨1,2,6300⟩ ⟨1,2,6300⟩ _ Erdos132.IntegralReference.Page20.row429_consistent (by decide)
    Erdos132.NineProjective.Page31.row429_checked Erdos132.IntegralProjection.Page20.row429_checked
    align Erdos132.NineQuartetCensus.Page62.row429 Erdos132.NineQuartetCensus.Binding62.labels429 geometry counts Erdos132.NineQuartetCensus.Page62.row429_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row429_three

theorem row430_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa8045b0206602ca70caa26c9688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row430.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower62.row430_checked
  have info : Erdos132.NineQuartetCensus.Binding62.geometry430.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry430.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry430.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding62.geometry430.circles=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry430.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry430.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding62.row430_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row430 Erdos132.IntegralProjection.Page20.model430 Erdos132.IntegralProjection.Page20.old430 Erdos132.IntegralAnchor.Page62.row430 Erdos132.NineQuartetCensus.Binding62.geometry430
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page20.row430_consistent (by decide)
    Erdos132.NineProjective.Page31.row430_checked Erdos132.IntegralProjection.Page20.row430_checked
    align Erdos132.NineQuartetCensus.Page62.row430 Erdos132.NineQuartetCensus.Binding62.labels430 geometry counts Erdos132.NineQuartetCensus.Page62.row430_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row430_three

theorem row432_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x91472251464b48889c654509688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row432.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower62.row432_checked
  have info : Erdos132.NineQuartetCensus.Binding62.geometry432.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry432.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry432.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding62.geometry432.circles=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry432.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry432.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding62.row432_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row432 Erdos132.IntegralProjection.Page20.model432 Erdos132.IntegralProjection.Page20.old432 Erdos132.IntegralAnchor.Page62.row432 Erdos132.NineQuartetCensus.Binding62.geometry432
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page20.row432_consistent (by decide)
    Erdos132.NineProjective.Page31.row432_checked Erdos132.IntegralProjection.Page20.row432_checked
    align Erdos132.NineQuartetCensus.Page62.row432 Erdos132.NineQuartetCensus.Binding62.labels432 geometry counts Erdos132.NineQuartetCensus.Page62.row432_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row432_three

theorem row433_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x824109924b64261164a2c909688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row433.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower62.row433_checked
  have info : Erdos132.NineQuartetCensus.Binding62.geometry433.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry433.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry433.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding62.geometry433.circles=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry433.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry433.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding62.row433_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row433 Erdos132.IntegralProjection.Page20.model433 Erdos132.IntegralProjection.Page20.old433 Erdos132.IntegralAnchor.Page62.row433 Erdos132.NineQuartetCensus.Binding62.geometry433
    ⟨1,2,12⟩ ⟨1,2,12⟩ _ Erdos132.IntegralReference.Page20.row433_consistent (by decide)
    Erdos132.NineProjective.Page31.row433_checked Erdos132.IntegralProjection.Page20.row433_checked
    align Erdos132.NineQuartetCensus.Page62.row433 Erdos132.NineQuartetCensus.Binding62.labels433 geometry counts Erdos132.NineQuartetCensus.Page62.row433_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row433_three

theorem row434_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x924804520512109a1434c051688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row434.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower62.row434_checked
  have info : Erdos132.NineQuartetCensus.Binding62.geometry434.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry434.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry434.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding62.geometry434.circles=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry434.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding62.geometry434.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding62.row434_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row434 Erdos132.IntegralProjection.Page20.model434 Erdos132.IntegralProjection.Page20.old434 Erdos132.IntegralAnchor.Page62.row434 Erdos132.NineQuartetCensus.Binding62.geometry434
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page20.row434_consistent (by decide)
    Erdos132.NineProjective.Page31.row434_checked Erdos132.IntegralProjection.Page20.row434_checked
    align Erdos132.NineQuartetCensus.Page62.row434 Erdos132.NineQuartetCensus.Binding62.labels434 geometry counts Erdos132.NineQuartetCensus.Page62.row434_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row434_three

end Erdos132.NineQuartetCensus.Physical62
