import NineCoreRealization
import NineLowerPage56
import NineQuartetPage56
import IntegralBindingPage18

namespace Erdos132.NineQuartetCensus.Physical56
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row396_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d56d4695514e566a6a12e3488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row396.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower56.row396_checked
  have info : Erdos132.NineQuartetCensus.Binding56.geometry396.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry396.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry396.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding56.geometry396.circles=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry396.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry396.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding56.row396_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row396 Erdos132.IntegralProjection.Page18.model396 Erdos132.IntegralProjection.Page18.old396 Erdos132.IntegralAnchor.Page56.row396 Erdos132.NineQuartetCensus.Binding56.geometry396
    ⟨1,2,120⟩ ⟨1,2,120⟩ _ Erdos132.IntegralReference.Page18.row396_consistent (by decide)
    Erdos132.NineProjective.Page28.row396_checked Erdos132.IntegralProjection.Page18.row396_checked
    align Erdos132.NineQuartetCensus.Page56.row396 Erdos132.NineQuartetCensus.Binding56.labels396 geometry counts Erdos132.NineQuartetCensus.Page56.row396_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row396_three

theorem row397_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa622e164d315aa592ab29b23488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row397.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower56.row397_checked
  have info : Erdos132.NineQuartetCensus.Binding56.geometry397.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry397.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry397.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding56.geometry397.circles=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry397.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry397.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding56.row397_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row397 Erdos132.IntegralProjection.Page18.model397 Erdos132.IntegralProjection.Page18.old397 Erdos132.IntegralAnchor.Page56.row397 Erdos132.NineQuartetCensus.Binding56.geometry397
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page18.row397_consistent (by decide)
    Erdos132.NineProjective.Page28.row397_checked Erdos132.IntegralProjection.Page18.row397_checked
    align Erdos132.NineQuartetCensus.Page56.row397 Erdos132.NineQuartetCensus.Binding56.labels397 geometry counts Erdos132.NineQuartetCensus.Page56.row397_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row397_three

theorem row398_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb55aaaa2d053b40612b62163488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row398.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower56.row398_checked
  have info : Erdos132.NineQuartetCensus.Binding56.geometry398.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry398.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry398.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding56.geometry398.circles=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry398.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry398.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding56.row398_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row398 Erdos132.IntegralProjection.Page18.model398 Erdos132.IntegralProjection.Page18.old398 Erdos132.IntegralAnchor.Page56.row398 Erdos132.NineQuartetCensus.Binding56.geometry398
    ⟨1,2,24⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page18.row398_consistent (by decide)
    Erdos132.NineProjective.Page28.row398_checked Erdos132.IntegralProjection.Page18.row398_checked
    align Erdos132.NineQuartetCensus.Page56.row398 Erdos132.NineQuartetCensus.Binding56.labels398 geometry counts Erdos132.NineQuartetCensus.Page56.row398_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row398_three

theorem row399_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6da75bb6b6d3aa38eb895963488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row399.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower56.row399_checked
  have info : Erdos132.NineQuartetCensus.Binding56.geometry399.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry399.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry399.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding56.geometry399.circles=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry399.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry399.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding56.row399_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row399 Erdos132.IntegralProjection.Page18.model399 Erdos132.IntegralProjection.Page18.old399 Erdos132.IntegralAnchor.Page56.row399 Erdos132.NineQuartetCensus.Binding56.geometry399
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page18.row399_consistent (by decide)
    Erdos132.NineProjective.Page28.row399_checked Erdos132.IntegralProjection.Page18.row399_checked
    align Erdos132.NineQuartetCensus.Page56.row399 Erdos132.NineQuartetCensus.Binding56.labels399 geometry counts Erdos132.NineQuartetCensus.Page56.row399_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row399_three

theorem row400_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6db8dc51a8dc6d009c00b880688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row400.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower56.row400_checked
  have info : Erdos132.NineQuartetCensus.Binding56.geometry400.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry400.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry400.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding56.geometry400.circles=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry400.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding56.geometry400.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding56.row400_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row400 Erdos132.IntegralProjection.Page18.model400 Erdos132.IntegralProjection.Page18.old400 Erdos132.IntegralAnchor.Page56.row400 Erdos132.NineQuartetCensus.Binding56.geometry400
    ⟨1,2,3780⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page18.row400_consistent (by decide)
    Erdos132.NineProjective.Page28.row400_checked Erdos132.IntegralProjection.Page18.row400_checked
    align Erdos132.NineQuartetCensus.Page56.row400 Erdos132.NineQuartetCensus.Binding56.labels400 geometry counts Erdos132.NineQuartetCensus.Page56.row400_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row400_three

end Erdos132.NineQuartetCensus.Physical56
