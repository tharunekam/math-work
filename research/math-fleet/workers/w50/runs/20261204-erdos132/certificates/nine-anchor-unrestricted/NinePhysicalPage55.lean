import NineCoreRealization
import NineLowerPage55
import NineQuartetPage55
import IntegralBindingPage18

namespace Erdos132.NineQuartetCensus.Physical55
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row391_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24936411440a81090446a423488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row391.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower55.row391_checked
  have info : Erdos132.NineQuartetCensus.Binding55.geometry391.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry391.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry391.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding55.geometry391.circles=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry391.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry391.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding55.row391_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row391 Erdos132.IntegralProjection.Page18.model391 Erdos132.IntegralProjection.Page18.old391 Erdos132.IntegralAnchor.Page55.row391 Erdos132.NineQuartetCensus.Binding55.geometry391
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page18.row391_consistent (by decide)
    Erdos132.NineProjective.Page27.row391_checked Erdos132.IntegralProjection.Page18.row391_checked
    align Erdos132.NineQuartetCensus.Page55.row391 Erdos132.NineQuartetCensus.Binding55.labels391 geometry counts Erdos132.NineQuartetCensus.Page55.row391_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row391_three

theorem row392_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x144b68114290715354463488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row392.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower55.row392_checked
  have info : Erdos132.NineQuartetCensus.Binding55.geometry392.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry392.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry392.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding55.geometry392.circles=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry392.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry392.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding55.row392_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row392 Erdos132.IntegralProjection.Page18.model392 Erdos132.IntegralProjection.Page18.old392 Erdos132.IntegralAnchor.Page55.row392 Erdos132.NineQuartetCensus.Binding55.geometry392
    ⟨1,3,270⟩ ⟨1,3,270⟩ _ Erdos132.IntegralReference.Page18.row392_consistent (by decide)
    Erdos132.NineProjective.Page27.row392_checked Erdos132.IntegralProjection.Page18.row392_checked
    align Erdos132.NineQuartetCensus.Page55.row392 Erdos132.NineQuartetCensus.Binding55.labels392 geometry counts Erdos132.NineQuartetCensus.Page55.row392_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row392_three

theorem row393_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x91c11c0a37108ac41b5280a3488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row393.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower55.row393_checked
  have info : Erdos132.NineQuartetCensus.Binding55.geometry393.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry393.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry393.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding55.geometry393.circles=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry393.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry393.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding55.row393_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row393 Erdos132.IntegralProjection.Page18.model393 Erdos132.IntegralProjection.Page18.old393 Erdos132.IntegralAnchor.Page55.row393 Erdos132.NineQuartetCensus.Binding55.geometry393
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page18.row393_consistent (by decide)
    Erdos132.NineProjective.Page27.row393_checked Erdos132.IntegralProjection.Page18.row393_checked
    align Erdos132.NineQuartetCensus.Page55.row393 Erdos132.NineQuartetCensus.Binding55.labels393 geometry counts Erdos132.NineQuartetCensus.Page55.row393_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row393_three

theorem row394_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db8dc12241c610a2a9190a3488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row394.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower55.row394_checked
  have info : Erdos132.NineQuartetCensus.Binding55.geometry394.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry394.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry394.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding55.geometry394.circles=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry394.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry394.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding55.row394_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row394 Erdos132.IntegralProjection.Page18.model394 Erdos132.IntegralProjection.Page18.old394 Erdos132.IntegralAnchor.Page55.row394 Erdos132.NineQuartetCensus.Binding55.geometry394
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page18.row394_consistent (by decide)
    Erdos132.NineProjective.Page27.row394_checked Erdos132.IntegralProjection.Page18.row394_checked
    align Erdos132.NineQuartetCensus.Page55.row394 Erdos132.NineQuartetCensus.Binding55.labels394 geometry counts Erdos132.NineQuartetCensus.Page55.row394_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row394_three

theorem row395_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24930c06121441061a5290a3488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row395.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower55.row395_checked
  have info : Erdos132.NineQuartetCensus.Binding55.geometry395.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry395.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry395.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding55.geometry395.circles=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry395.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding55.geometry395.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding55.row395_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row395 Erdos132.IntegralProjection.Page18.model395 Erdos132.IntegralProjection.Page18.old395 Erdos132.IntegralAnchor.Page55.row395 Erdos132.NineQuartetCensus.Binding55.geometry395
    ⟨1,3,540⟩ ⟨1,3,540⟩ _ Erdos132.IntegralReference.Page18.row395_consistent (by decide)
    Erdos132.NineProjective.Page27.row395_checked Erdos132.IntegralProjection.Page18.row395_checked
    align Erdos132.NineQuartetCensus.Page55.row395 Erdos132.NineQuartetCensus.Binding55.labels395 geometry counts Erdos132.NineQuartetCensus.Page55.row395_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row395_three

end Erdos132.NineQuartetCensus.Physical55
