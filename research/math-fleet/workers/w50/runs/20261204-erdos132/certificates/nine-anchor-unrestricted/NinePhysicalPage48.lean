import NineCoreRealization
import NineLowerPage48
import NineQuartetPage48
import IntegralBindingPage16

namespace Erdos132.NineQuartetCensus.Physical48
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row340_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x88c96d80a96288bb152d3aa3288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row340.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower48.row340_checked
  have info : Erdos132.NineQuartetCensus.Binding48.geometry340.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry340.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry340.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding48.geometry340.circles=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry340.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry340.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding48.row340_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row340 Erdos132.IntegralProjection.Page16.model340 Erdos132.IntegralProjection.Page16.old340 Erdos132.IntegralAnchor.Page48.row340 Erdos132.NineQuartetCensus.Binding48.geometry340
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page16.row340_consistent (by decide)
    Erdos132.NineProjective.Page24.row340_checked Erdos132.IntegralProjection.Page16.row340_checked
    align Erdos132.NineQuartetCensus.Page48.row340 Erdos132.NineQuartetCensus.Binding48.labels340 geometry counts Erdos132.NineQuartetCensus.Page48.row340_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row340_three

theorem row341_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x104145904141360309363288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row341.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower48.row341_checked
  have info : Erdos132.NineQuartetCensus.Binding48.geometry341.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry341.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry341.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding48.geometry341.circles=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry341.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry341.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding48.row341_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row341 Erdos132.IntegralProjection.Page16.model341 Erdos132.IntegralProjection.Page16.old341 Erdos132.IntegralAnchor.Page48.row341 Erdos132.NineQuartetCensus.Binding48.geometry341
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page16.row341_consistent (by decide)
    Erdos132.NineProjective.Page24.row341_checked Erdos132.IntegralProjection.Page16.row341_checked
    align Erdos132.NineQuartetCensus.Page48.row341 Erdos132.NineQuartetCensus.Binding48.labels341 geometry counts Erdos132.NineQuartetCensus.Page48.row341_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row341_three

theorem row342_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xc3a0315b029b590e1363288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row342.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower48.row342_checked
  have info : Erdos132.NineQuartetCensus.Binding48.geometry342.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry342.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry342.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding48.geometry342.circles=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry342.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry342.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding48.row342_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row342 Erdos132.IntegralProjection.Page16.model342 Erdos132.IntegralProjection.Page16.old342 Erdos132.IntegralAnchor.Page48.row342 Erdos132.NineQuartetCensus.Binding48.geometry342
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page16.row342_consistent (by decide)
    Erdos132.NineProjective.Page24.row342_checked Erdos132.IntegralProjection.Page16.row342_checked
    align Erdos132.NineQuartetCensus.Page48.row342 Erdos132.NineQuartetCensus.Binding48.labels342 geometry counts Erdos132.NineQuartetCensus.Page48.row342_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row342_three

theorem row343_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24934d2cd66b3680e91638c0488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row343.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower48.row343_checked
  have info : Erdos132.NineQuartetCensus.Binding48.geometry343.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry343.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry343.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding48.geometry343.circles=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry343.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry343.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding48.row343_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row343 Erdos132.IntegralProjection.Page16.model343 Erdos132.IntegralProjection.Page16.old343 Erdos132.IntegralAnchor.Page48.row343 Erdos132.NineQuartetCensus.Binding48.geometry343
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page16.row343_consistent (by decide)
    Erdos132.NineProjective.Page24.row343_checked Erdos132.IntegralProjection.Page16.row343_checked
    align Erdos132.NineQuartetCensus.Page48.row343 Erdos132.NineQuartetCensus.Binding48.labels343 geometry counts Erdos132.NineQuartetCensus.Page48.row343_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row343_three

theorem row346_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4ed6c5ae875542b8ad1192d0488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row346.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower48.row346_checked
  have info : Erdos132.NineQuartetCensus.Binding48.geometry346.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry346.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry346.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding48.geometry346.circles=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry346.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding48.geometry346.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding48.row346_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row346 Erdos132.IntegralProjection.Page16.model346 Erdos132.IntegralProjection.Page16.old346 Erdos132.IntegralAnchor.Page48.row346 Erdos132.NineQuartetCensus.Binding48.geometry346
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page16.row346_consistent (by decide)
    Erdos132.NineProjective.Page24.row346_checked Erdos132.IntegralProjection.Page16.row346_checked
    align Erdos132.NineQuartetCensus.Page48.row346 Erdos132.NineQuartetCensus.Binding48.labels346 geometry counts Erdos132.NineQuartetCensus.Page48.row346_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row346_three

end Erdos132.NineQuartetCensus.Physical48
