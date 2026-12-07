import NineCoreRealization
import NineLowerPage01
import NineQuartetPage01
import IntegralBindingPage00

namespace Erdos132.NineQuartetCensus.Physical01
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row6_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4c01c28a6586d205a208448200 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row6.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower01.row6_checked
  have info : Erdos132.NineQuartetCensus.Binding01.geometry6.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry6.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry6.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding01.geometry6.circles=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry6.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry6.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding01.row6_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row6 Erdos132.IntegralProjection.Page00.model6 Erdos132.IntegralProjection.Page00.old6 Erdos132.IntegralAnchor.Page01.row6 Erdos132.NineQuartetCensus.Binding01.geometry6
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page00.row6_consistent (by decide)
    Erdos132.NineProjective.Page00.row6_checked Erdos132.IntegralProjection.Page00.row6_checked
    align Erdos132.NineQuartetCensus.Page01.row6 Erdos132.NineQuartetCensus.Binding01.labels6 geometry counts Erdos132.NineQuartetCensus.Page01.row6_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row6_three

theorem row7_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4a209205292a8ac12449b291200 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row7.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower01.row7_checked
  have info : Erdos132.NineQuartetCensus.Binding01.geometry7.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry7.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry7.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding01.geometry7.circles=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry7.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry7.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding01.row7_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row7 Erdos132.IntegralProjection.Page00.model7 Erdos132.IntegralProjection.Page00.old7 Erdos132.IntegralAnchor.Page01.row7 Erdos132.NineQuartetCensus.Binding01.geometry7
    ⟨1,2,12⟩ ⟨1,2,12⟩ _ Erdos132.IntegralReference.Page00.row7_consistent (by decide)
    Erdos132.NineProjective.Page00.row7_checked Erdos132.IntegralProjection.Page00.row7_checked
    align Erdos132.NineQuartetCensus.Page01.row7 Erdos132.NineQuartetCensus.Binding01.labels7 geometry counts Erdos132.NineQuartetCensus.Page01.row7_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row7_three

theorem row13_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa6d4e32130422db4ca00128a200 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row13.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower01.row13_checked
  have info : Erdos132.NineQuartetCensus.Binding01.geometry13.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry13.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry13.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding01.geometry13.circles=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry13.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry13.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding01.row13_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row13 Erdos132.IntegralProjection.Page00.model13 Erdos132.IntegralProjection.Page00.old13 Erdos132.IntegralAnchor.Page01.row13 Erdos132.NineQuartetCensus.Binding01.geometry13
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page00.row13_consistent (by decide)
    Erdos132.NineProjective.Page00.row13_checked Erdos132.IntegralProjection.Page00.row13_checked
    align Erdos132.NineQuartetCensus.Page01.row13 Erdos132.NineQuartetCensus.Binding01.labels13 geometry counts Erdos132.NineQuartetCensus.Page01.row13_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row13_three

theorem row15_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb55a69b6d252b0b25d69071a200 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row15.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower01.row15_checked
  have info : Erdos132.NineQuartetCensus.Binding01.geometry15.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry15.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry15.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding01.geometry15.circles=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry15.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry15.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding01.row15_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row15 Erdos132.IntegralProjection.Page00.model15 Erdos132.IntegralProjection.Page00.old15 Erdos132.IntegralAnchor.Page01.row15 Erdos132.NineQuartetCensus.Binding01.geometry15
    ⟨1,2,16380⟩ ⟨1,2,16380⟩ _ Erdos132.IntegralReference.Page00.row15_consistent (by decide)
    Erdos132.NineProjective.Page00.row15_checked Erdos132.IntegralProjection.Page00.row15_checked
    align Erdos132.NineQuartetCensus.Page01.row15 Erdos132.NineQuartetCensus.Binding01.labels15 geometry counts Erdos132.NineQuartetCensus.Page01.row15_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row15_three

theorem row16_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d2ddb2b3615286e98c891a200 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row16.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower01.row16_checked
  have info : Erdos132.NineQuartetCensus.Binding01.geometry16.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry16.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry16.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding01.geometry16.circles=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry16.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding01.geometry16.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding01.row16_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row16 Erdos132.IntegralProjection.Page00.model16 Erdos132.IntegralProjection.Page00.old16 Erdos132.IntegralAnchor.Page01.row16 Erdos132.NineQuartetCensus.Binding01.geometry16
    ⟨1,2,16380⟩ ⟨1,2,16380⟩ _ Erdos132.IntegralReference.Page00.row16_consistent (by decide)
    Erdos132.NineProjective.Page00.row16_checked Erdos132.IntegralProjection.Page00.row16_checked
    align Erdos132.NineQuartetCensus.Page01.row16 Erdos132.NineQuartetCensus.Binding01.labels16 geometry counts Erdos132.NineQuartetCensus.Page01.row16_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row16_three

end Erdos132.NineQuartetCensus.Physical01
