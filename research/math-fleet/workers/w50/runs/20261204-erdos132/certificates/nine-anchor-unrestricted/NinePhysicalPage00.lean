import NineCoreRealization
import NineLowerPage00
import NineQuartetPage00
import IntegralBindingPage00

namespace Erdos132.NineQuartetCensus.Physical00
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row1_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x964b1c8e37137237236da249000 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row1.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower00.row1_checked
  have info : Erdos132.NineQuartetCensus.Binding00.geometry1.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry1.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry1.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding00.geometry1.circles=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry1.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry1.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding00.row1_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row1 Erdos132.IntegralProjection.Page00.model1 Erdos132.IntegralProjection.Page00.old1 Erdos132.IntegralAnchor.Page00.row1 Erdos132.NineQuartetCensus.Binding00.geometry1
    ⟨1,3,48⟩ ⟨1,3,48⟩ _ Erdos132.IntegralReference.Page00.row1_consistent (by decide)
    Erdos132.NineProjective.Page00.row1_checked Erdos132.IntegralProjection.Page00.row1_checked
    align Erdos132.NineQuartetCensus.Page00.row1 Erdos132.NineQuartetCensus.Binding00.labels1 geometry counts Erdos132.NineQuartetCensus.Page00.row1_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row1_three

theorem row2_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xadb7034c36830d14c2688489000 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row2.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower00.row2_checked
  have info : Erdos132.NineQuartetCensus.Binding00.geometry2.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry2.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry2.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding00.geometry2.circles=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry2.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry2.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding00.row2_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row2 Erdos132.IntegralProjection.Page00.model2 Erdos132.IntegralProjection.Page00.old2 Erdos132.IntegralAnchor.Page00.row2 Erdos132.NineQuartetCensus.Binding00.geometry2
    ⟨1,2,180⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page00.row2_consistent (by decide)
    Erdos132.NineProjective.Page00.row2_checked Erdos132.IntegralProjection.Page00.row2_checked
    align Erdos132.NineQuartetCensus.Page00.row2 Erdos132.NineQuartetCensus.Binding00.labels2 geometry counts Erdos132.NineQuartetCensus.Page00.row2_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row2_three

theorem row3_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x4924514d1689682058414689000 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row3.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower00.row3_checked
  have info : Erdos132.NineQuartetCensus.Binding00.geometry3.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry3.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry3.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding00.geometry3.circles=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry3.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry3.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding00.row3_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row3 Erdos132.IntegralProjection.Page00.model3 Erdos132.IntegralProjection.Page00.old3 Erdos132.IntegralAnchor.Page00.row3 Erdos132.NineQuartetCensus.Binding00.geometry3
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page00.row3_consistent (by decide)
    Erdos132.NineProjective.Page00.row3_checked Erdos132.IntegralProjection.Page00.row3_checked
    align Erdos132.NineQuartetCensus.Page00.row3 Erdos132.NineQuartetCensus.Binding00.labels3 geometry counts Erdos132.NineQuartetCensus.Page00.row3_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row3_three

theorem row4_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xaad32088a901812221682451000 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row4.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower00.row4_checked
  have info : Erdos132.NineQuartetCensus.Binding00.geometry4.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry4.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry4.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding00.geometry4.circles=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry4.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry4.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding00.row4_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row4 Erdos132.IntegralProjection.Page00.model4 Erdos132.IntegralProjection.Page00.old4 Erdos132.IntegralAnchor.Page00.row4 Erdos132.NineQuartetCensus.Binding00.geometry4
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page00.row4_consistent (by decide)
    Erdos132.NineProjective.Page00.row4_checked Erdos132.IntegralProjection.Page00.row4_checked
    align Erdos132.NineQuartetCensus.Page00.row4 Erdos132.NineQuartetCensus.Binding00.labels4 geometry counts Erdos132.NineQuartetCensus.Page00.row4_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row4_three

theorem row5_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92114d12364825b448200208200 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page00.row5.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower00.row5_checked
  have info : Erdos132.NineQuartetCensus.Binding00.geometry5.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry5.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry5.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding00.geometry5.circles=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry5.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding00.geometry5.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding00.row5_checked
  exact realized_nine_core Erdos132.NineProjective.Page00.row5 Erdos132.IntegralProjection.Page00.model5 Erdos132.IntegralProjection.Page00.old5 Erdos132.IntegralAnchor.Page00.row5 Erdos132.NineQuartetCensus.Binding00.geometry5
    ⟨1,2,12⟩ ⟨1,2,12⟩ _ Erdos132.IntegralReference.Page00.row5_consistent (by decide)
    Erdos132.NineProjective.Page00.row5_checked Erdos132.IntegralProjection.Page00.row5_checked
    align Erdos132.NineQuartetCensus.Page00.row5 Erdos132.NineQuartetCensus.Binding00.labels5 geometry counts Erdos132.NineQuartetCensus.Page00.row5_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row5_three

end Erdos132.NineQuartetCensus.Physical00
