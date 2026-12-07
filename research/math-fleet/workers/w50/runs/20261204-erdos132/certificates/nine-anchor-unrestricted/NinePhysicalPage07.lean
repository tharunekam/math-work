import NineCoreRealization
import NineLowerPage07
import NineQuartetPage07
import IntegralBindingPage02

namespace Erdos132.NineQuartetCensus.Physical07
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row65_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xad2749b6d24b2e265c6986c9440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row65.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower07.row65_checked
  have info : Erdos132.NineQuartetCensus.Binding07.geometry65.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry65.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry65.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding07.geometry65.circles=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry65.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry65.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding07.row65_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row65 Erdos132.IntegralProjection.Page02.model65 Erdos132.IntegralProjection.Page02.old65 Erdos132.IntegralAnchor.Page07.row65 Erdos132.NineQuartetCensus.Binding07.geometry65
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page02.row65_consistent (by decide)
    Erdos132.NineProjective.Page03.row65_checked Erdos132.IntegralProjection.Page02.row65_checked
    align Erdos132.NineQuartetCensus.Page07.row65 Erdos132.NineQuartetCensus.Binding07.labels65 geometry counts Erdos132.NineQuartetCensus.Page07.row65_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row65_three

theorem row67_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xad71a80b05a2636d4860299440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row67.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower07.row67_checked
  have info : Erdos132.NineQuartetCensus.Binding07.geometry67.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry67.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry67.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding07.geometry67.circles=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry67.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry67.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding07.row67_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row67 Erdos132.IntegralProjection.Page02.model67 Erdos132.IntegralProjection.Page02.old67 Erdos132.IntegralAnchor.Page07.row67 Erdos132.NineQuartetCensus.Binding07.geometry67
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page02.row67_consistent (by decide)
    Erdos132.NineProjective.Page03.row67_checked Erdos132.IntegralProjection.Page02.row67_checked
    align Erdos132.NineQuartetCensus.Page07.row67 Erdos132.NineQuartetCensus.Binding07.labels67 geometry counts Erdos132.NineQuartetCensus.Page07.row67_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row67_three

theorem row71_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2c365a5c35b85a940719440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row71.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower07.row71_checked
  have info : Erdos132.NineQuartetCensus.Binding07.geometry71.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry71.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry71.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding07.geometry71.circles=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry71.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry71.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding07.row71_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row71 Erdos132.IntegralProjection.Page02.model71 Erdos132.IntegralProjection.Page02.old71 Erdos132.IntegralAnchor.Page07.row71 Erdos132.NineQuartetCensus.Binding07.geometry71
    ⟨1,2,16380⟩ ⟨1,2,16380⟩ _ Erdos132.IntegralReference.Page02.row71_consistent (by decide)
    Erdos132.NineProjective.Page03.row71_checked Erdos132.IntegralProjection.Page02.row71_checked
    align Erdos132.NineQuartetCensus.Page07.row71 Erdos132.NineQuartetCensus.Binding07.labels71 geometry counts Erdos132.NineQuartetCensus.Page07.row71_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row71_three

theorem row72_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb5d569a2a165a5956a4d8b19440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row72.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower07.row72_checked
  have info : Erdos132.NineQuartetCensus.Binding07.geometry72.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry72.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry72.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding07.geometry72.circles=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry72.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry72.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding07.row72_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row72 Erdos132.IntegralProjection.Page02.model72 Erdos132.IntegralProjection.Page02.old72 Erdos132.IntegralAnchor.Page07.row72 Erdos132.NineQuartetCensus.Binding07.geometry72
    ⟨1,2,54⟩ ⟨1,2,54⟩ _ Erdos132.IntegralReference.Page02.row72_consistent (by decide)
    Erdos132.NineProjective.Page03.row72_checked Erdos132.IntegralProjection.Page02.row72_checked
    align Erdos132.NineQuartetCensus.Page07.row72 Erdos132.NineQuartetCensus.Binding07.labels72 geometry counts Erdos132.NineQuartetCensus.Page07.row72_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row72_three

theorem row74_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb55aebaada92a2868515c602440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row74.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower07.row74_checked
  have info : Erdos132.NineQuartetCensus.Binding07.geometry74.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry74.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry74.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding07.geometry74.circles=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry74.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding07.geometry74.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding07.row74_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row74 Erdos132.IntegralProjection.Page02.model74 Erdos132.IntegralProjection.Page02.old74 Erdos132.IntegralAnchor.Page07.row74 Erdos132.NineQuartetCensus.Binding07.geometry74
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page02.row74_consistent (by decide)
    Erdos132.NineProjective.Page03.row74_checked Erdos132.IntegralProjection.Page02.row74_checked
    align Erdos132.NineQuartetCensus.Page07.row74 Erdos132.NineQuartetCensus.Binding07.labels74 geometry counts Erdos132.NineQuartetCensus.Page07.row74_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row74_three

end Erdos132.NineQuartetCensus.Physical07
