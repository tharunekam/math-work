import NineCoreRealization
import NineLowerPage74
import NineQuartetPage74
import IntegralBindingPage24

namespace Erdos132.NineQuartetCensus.Physical74
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row514_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4940928d082321561c46205b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row514.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower74.row514_checked
  have info : Erdos132.NineQuartetCensus.Binding74.geometry514.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry514.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry514.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding74.geometry514.circles=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry514.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry514.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding74.row514_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row514 Erdos132.IntegralProjection.Page24.model514 Erdos132.IntegralProjection.Page24.old514 Erdos132.IntegralAnchor.Page74.row514 Erdos132.NineQuartetCensus.Binding74.geometry514
    ⟨1,3,180⟩ ⟨1,3,180⟩ _ Erdos132.IntegralReference.Page24.row514_consistent (by decide)
    Erdos132.NineProjective.Page37.row514_checked Erdos132.IntegralProjection.Page24.row514_checked
    align Erdos132.NineQuartetCensus.Page74.row514 Erdos132.NineQuartetCensus.Binding74.labels514 geometry counts Erdos132.NineQuartetCensus.Page74.row514_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row514_three

theorem row515_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9219222d432c29c65ab0245b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row515.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower74.row515_checked
  have info : Erdos132.NineQuartetCensus.Binding74.geometry515.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry515.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry515.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding74.geometry515.circles=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry515.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry515.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding74.row515_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row515 Erdos132.IntegralProjection.Page24.model515 Erdos132.IntegralProjection.Page24.old515 Erdos132.IntegralAnchor.Page74.row515 Erdos132.NineQuartetCensus.Binding74.geometry515
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page24.row515_consistent (by decide)
    Erdos132.NineProjective.Page37.row515_checked Erdos132.IntegralProjection.Page24.row515_checked
    align Erdos132.NineQuartetCensus.Page74.row515 Erdos132.NineQuartetCensus.Binding74.labels515 geometry counts Erdos132.NineQuartetCensus.Page74.row515_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row515_three

theorem row516_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xd80110ca0c00ac8a12a469b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row516.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower74.row516_checked
  have info : Erdos132.NineQuartetCensus.Binding74.geometry516.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry516.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry516.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding74.geometry516.circles=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry516.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry516.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding74.row516_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row516 Erdos132.IntegralProjection.Page24.model516 Erdos132.IntegralProjection.Page24.old516 Erdos132.IntegralAnchor.Page74.row516 Erdos132.NineQuartetCensus.Binding74.geometry516
    ⟨1,2,651222⟩ ⟨1,2,651222⟩ _ Erdos132.IntegralReference.Page24.row516_consistent (by decide)
    Erdos132.NineProjective.Page37.row516_checked Erdos132.IntegralProjection.Page24.row516_checked
    align Erdos132.NineQuartetCensus.Page74.row516 Erdos132.NineQuartetCensus.Binding74.labels516 geometry counts Erdos132.NineQuartetCensus.Page74.row516_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row516_three

theorem row517_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8eab6a72882c8800014a591b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row517.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower74.row517_checked
  have info : Erdos132.NineQuartetCensus.Binding74.geometry517.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry517.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry517.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding74.geometry517.circles=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry517.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry517.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding74.row517_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row517 Erdos132.IntegralProjection.Page24.model517 Erdos132.IntegralProjection.Page24.old517 Erdos132.IntegralAnchor.Page74.row517 Erdos132.NineQuartetCensus.Binding74.geometry517
    ⟨1,3,1260⟩ ⟨1,3,1260⟩ _ Erdos132.IntegralReference.Page24.row517_consistent (by decide)
    Erdos132.NineProjective.Page37.row517_checked Erdos132.IntegralProjection.Page24.row517_checked
    align Erdos132.NineQuartetCensus.Page74.row517 Erdos132.NineQuartetCensus.Binding74.labels517 geometry counts Erdos132.NineQuartetCensus.Page74.row517_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row517_three

theorem row518_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6ab6a0c555d09d883958623688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row518.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower74.row518_checked
  have info : Erdos132.NineQuartetCensus.Binding74.geometry518.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry518.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry518.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding74.geometry518.circles=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry518.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding74.geometry518.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding74.row518_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row518 Erdos132.IntegralProjection.Page24.model518 Erdos132.IntegralProjection.Page24.old518 Erdos132.IntegralAnchor.Page74.row518 Erdos132.NineQuartetCensus.Binding74.geometry518
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page24.row518_consistent (by decide)
    Erdos132.NineProjective.Page37.row518_checked Erdos132.IntegralProjection.Page24.row518_checked
    align Erdos132.NineQuartetCensus.Page74.row518 Erdos132.NineQuartetCensus.Binding74.labels518 geometry counts Erdos132.NineQuartetCensus.Page74.row518_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row518_three

end Erdos132.NineQuartetCensus.Physical74
