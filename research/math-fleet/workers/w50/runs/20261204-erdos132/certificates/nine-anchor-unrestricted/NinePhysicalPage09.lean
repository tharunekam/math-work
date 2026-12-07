import NineCoreRealization
import NineLowerPage09
import NineQuartetPage09
import IntegralBindingPage03

namespace Erdos132.NineQuartetCensus.Physical09
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row82_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x2590490d052845da0aadc0da440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row82.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower09.row82_checked
  have info : Erdos132.NineQuartetCensus.Binding09.geometry82.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry82.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry82.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding09.geometry82.circles=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry82.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry82.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding09.row82_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row82 Erdos132.IntegralProjection.Page03.model82 Erdos132.IntegralProjection.Page03.old82 Erdos132.IntegralAnchor.Page09.row82 Erdos132.NineQuartetCensus.Binding09.geometry82
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page03.row82_consistent (by decide)
    Erdos132.NineProjective.Page04.row82_checked Erdos132.IntegralProjection.Page03.row82_checked
    align Erdos132.NineQuartetCensus.Page09.row82 Erdos132.NineQuartetCensus.Binding09.labels82 geometry counts Erdos132.NineQuartetCensus.Page09.row82_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row82_three

theorem row84_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x4a21141224dc4da11a4c18da440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row84.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower09.row84_checked
  have info : Erdos132.NineQuartetCensus.Binding09.geometry84.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry84.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry84.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding09.geometry84.circles=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry84.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry84.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding09.row84_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row84 Erdos132.IntegralProjection.Page03.model84 Erdos132.IntegralProjection.Page03.old84 Erdos132.IntegralAnchor.Page09.row84 Erdos132.NineQuartetCensus.Binding09.geometry84
    ⟨1,2,24⟩ ⟨1,2,48⟩ _ Erdos132.IntegralReference.Page03.row84_consistent (by decide)
    Erdos132.NineProjective.Page04.row84_checked Erdos132.IntegralProjection.Page03.row84_checked
    align Erdos132.NineQuartetCensus.Page09.row84 Erdos132.NineQuartetCensus.Binding09.labels84 geometry counts Erdos132.NineQuartetCensus.Page09.row84_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row84_three

theorem row85_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x108008800927046a381a8da440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row85.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower09.row85_checked
  have info : Erdos132.NineQuartetCensus.Binding09.geometry85.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry85.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry85.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding09.geometry85.circles=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry85.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry85.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding09.row85_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row85 Erdos132.IntegralProjection.Page03.model85 Erdos132.IntegralProjection.Page03.old85 Erdos132.IntegralAnchor.Page09.row85 Erdos132.NineQuartetCensus.Binding09.geometry85
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page03.row85_consistent (by decide)
    Erdos132.NineProjective.Page04.row85_checked Erdos132.IntegralProjection.Page03.row85_checked
    align Erdos132.NineQuartetCensus.Page09.row85 Erdos132.NineQuartetCensus.Binding09.labels85 geometry counts Erdos132.NineQuartetCensus.Page09.row85_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row85_three

theorem row86_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db09d0db96bb630d270171a440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row86.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower09.row86_checked
  have info : Erdos132.NineQuartetCensus.Binding09.geometry86.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry86.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry86.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding09.geometry86.circles=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry86.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry86.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding09.row86_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row86 Erdos132.IntegralProjection.Page03.model86 Erdos132.IntegralProjection.Page03.old86 Erdos132.IntegralAnchor.Page09.row86 Erdos132.NineQuartetCensus.Binding09.geometry86
    ⟨1,2,24⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page03.row86_consistent (by decide)
    Erdos132.NineProjective.Page04.row86_checked Erdos132.IntegralProjection.Page03.row86_checked
    align Erdos132.NineQuartetCensus.Page09.row86 Erdos132.NineQuartetCensus.Binding09.labels86 geometry counts Erdos132.NineQuartetCensus.Page09.row86_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row86_three

theorem row88_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xad3151b6d60376c568463443440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row88.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower09.row88_checked
  have info : Erdos132.NineQuartetCensus.Binding09.geometry88.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry88.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry88.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding09.geometry88.circles=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry88.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding09.geometry88.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding09.row88_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row88 Erdos132.IntegralProjection.Page03.model88 Erdos132.IntegralProjection.Page03.old88 Erdos132.IntegralAnchor.Page09.row88 Erdos132.NineQuartetCensus.Binding09.geometry88
    ⟨1,2,3780⟩ ⟨1,2,3780⟩ _ Erdos132.IntegralReference.Page03.row88_consistent (by decide)
    Erdos132.NineProjective.Page04.row88_checked Erdos132.IntegralProjection.Page03.row88_checked
    align Erdos132.NineQuartetCensus.Page09.row88 Erdos132.NineQuartetCensus.Binding09.labels88 geometry counts Erdos132.NineQuartetCensus.Page09.row88_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row88_three

end Erdos132.NineQuartetCensus.Physical09
