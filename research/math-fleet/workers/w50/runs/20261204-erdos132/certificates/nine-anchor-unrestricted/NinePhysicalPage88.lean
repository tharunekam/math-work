import NineCoreRealization
import NineLowerPage88
import NineQuartetPage88
import IntegralBindingPage29

namespace Erdos132.NineQuartetCensus.Physical88
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row599_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92446b211961554462aa935c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row599.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower88.row599_checked
  have info : Erdos132.NineQuartetCensus.Binding88.geometry599.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry599.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry599.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding88.geometry599.circles=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry599.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry599.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding88.row599_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row599 Erdos132.IntegralProjection.Page29.model599 Erdos132.IntegralProjection.Page29.old599 Erdos132.IntegralAnchor.Page88.row599 Erdos132.NineQuartetCensus.Binding88.geometry599
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page29.row599_consistent (by decide)
    Erdos132.NineProjective.Page44.row599_checked Erdos132.IntegralProjection.Page29.row599_checked
    align Erdos132.NineQuartetCensus.Page88.row599 Erdos132.NineQuartetCensus.Binding88.labels599 geometry counts Erdos132.NineQuartetCensus.Page88.row599_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row599_three

theorem row600_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x2492e96cb35275195a36455c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row600.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower88.row600_checked
  have info : Erdos132.NineQuartetCensus.Binding88.geometry600.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry600.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry600.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding88.geometry600.circles=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry600.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry600.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding88.row600_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row600 Erdos132.IntegralProjection.Page29.model600 Erdos132.IntegralProjection.Page29.old600 Erdos132.IntegralAnchor.Page88.row600 Erdos132.NineQuartetCensus.Binding88.geometry600
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page29.row600_consistent (by decide)
    Erdos132.NineProjective.Page44.row600_checked Erdos132.IntegralProjection.Page29.row600_checked
    align Erdos132.NineQuartetCensus.Page88.row600 Erdos132.NineQuartetCensus.Binding88.labels600 geometry counts Erdos132.NineQuartetCensus.Page88.row600_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row600_three

theorem row601_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa6d96c75cb61b5d96972bb5c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row601.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower88.row601_checked
  have info : Erdos132.NineQuartetCensus.Binding88.geometry601.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry601.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry601.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding88.geometry601.circles=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry601.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry601.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding88.row601_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row601 Erdos132.IntegralProjection.Page29.model601 Erdos132.IntegralProjection.Page29.old601 Erdos132.IntegralAnchor.Page88.row601 Erdos132.NineQuartetCensus.Binding88.geometry601
    ⟨1,2,36⟩ ⟨1,2,36⟩ _ Erdos132.IntegralReference.Page29.row601_consistent (by decide)
    Erdos132.NineProjective.Page44.row601_checked Erdos132.IntegralProjection.Page29.row601_checked
    align Erdos132.NineQuartetCensus.Page88.row601 Erdos132.NineQuartetCensus.Binding88.labels601 geometry counts Erdos132.NineQuartetCensus.Page88.row601_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row601_three

theorem row602_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d97042db90221b0e308d064688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row602.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower88.row602_checked
  have info : Erdos132.NineQuartetCensus.Binding88.geometry602.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry602.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry602.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding88.geometry602.circles=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry602.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry602.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding88.row602_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row602 Erdos132.IntegralProjection.Page29.model602 Erdos132.IntegralProjection.Page29.old602 Erdos132.IntegralAnchor.Page88.row602 Erdos132.NineQuartetCensus.Binding88.geometry602
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page29.row602_consistent (by decide)
    Erdos132.NineProjective.Page44.row602_checked Erdos132.IntegralProjection.Page29.row602_checked
    align Erdos132.NineQuartetCensus.Page88.row602 Erdos132.NineQuartetCensus.Binding88.labels602 geometry counts Erdos132.NineQuartetCensus.Page88.row602_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row602_three

theorem row603_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb69b69a953652a1862742464688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row603.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower88.row603_checked
  have info : Erdos132.NineQuartetCensus.Binding88.geometry603.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry603.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry603.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding88.geometry603.circles=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry603.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding88.geometry603.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding88.row603_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row603 Erdos132.IntegralProjection.Page29.model603 Erdos132.IntegralProjection.Page29.old603 Erdos132.IntegralAnchor.Page88.row603 Erdos132.NineQuartetCensus.Binding88.geometry603
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page29.row603_consistent (by decide)
    Erdos132.NineProjective.Page44.row603_checked Erdos132.IntegralProjection.Page29.row603_checked
    align Erdos132.NineQuartetCensus.Page88.row603 Erdos132.NineQuartetCensus.Binding88.labels603 geometry counts Erdos132.NineQuartetCensus.Page88.row603_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row603_three

end Erdos132.NineQuartetCensus.Physical88
