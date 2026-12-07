import NineCoreRealization
import NineLowerPage85
import NineQuartetPage85
import IntegralBindingPage28

namespace Erdos132.NineQuartetCensus.Physical85
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row582_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d56956d45151caa434c354688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row582.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower85.row582_checked
  have info : Erdos132.NineQuartetCensus.Binding85.geometry582.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry582.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry582.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding85.geometry582.circles=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry582.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry582.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding85.row582_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row582 Erdos132.IntegralProjection.Page28.model582 Erdos132.IntegralProjection.Page28.old582 Erdos132.IntegralAnchor.Page85.row582 Erdos132.NineQuartetCensus.Binding85.geometry582
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page28.row582_consistent (by decide)
    Erdos132.NineProjective.Page42.row582_checked Erdos132.IntegralProjection.Page28.row582_checked
    align Erdos132.NineQuartetCensus.Page85.row582 Erdos132.NineQuartetCensus.Binding85.labels582 geometry counts Erdos132.NineQuartetCensus.Page85.row582_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row582_three

theorem row583_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6e34db4987636250d570a754688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row583.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower85.row583_checked
  have info : Erdos132.NineQuartetCensus.Binding85.geometry583.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry583.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry583.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding85.geometry583.circles=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry583.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry583.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding85.row583_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row583 Erdos132.IntegralProjection.Page28.model583 Erdos132.IntegralProjection.Page28.old583 Erdos132.IntegralAnchor.Page85.row583 Erdos132.NineQuartetCensus.Binding85.geometry583
    ⟨1,2,36⟩ ⟨1,2,36⟩ _ Erdos132.IntegralReference.Page28.row583_consistent (by decide)
    Erdos132.NineProjective.Page42.row583_checked Erdos132.IntegralProjection.Page28.row583_checked
    align Erdos132.NineQuartetCensus.Page85.row583 Erdos132.NineQuartetCensus.Binding85.labels583 geometry counts Erdos132.NineQuartetCensus.Page85.row583_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row583_three

theorem row584_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db76b6ab4eba9c4eb4a5954688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row584.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower85.row584_checked
  have info : Erdos132.NineQuartetCensus.Binding85.geometry584.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry584.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry584.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding85.geometry584.circles=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry584.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry584.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding85.row584_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row584 Erdos132.IntegralProjection.Page28.model584 Erdos132.IntegralProjection.Page28.old584 Erdos132.IntegralAnchor.Page85.row584 Erdos132.NineQuartetCensus.Binding85.geometry584
    ⟨1,2,36⟩ ⟨1,2,36⟩ _ Erdos132.IntegralReference.Page28.row584_consistent (by decide)
    Erdos132.NineProjective.Page42.row584_checked Erdos132.IntegralProjection.Page28.row584_checked
    align Erdos132.NineQuartetCensus.Page85.row584 Erdos132.NineQuartetCensus.Binding85.labels584 geometry counts Erdos132.NineQuartetCensus.Page85.row584_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row584_three

theorem row585_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24144940155202d2a912ab54688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row585.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower85.row585_checked
  have info : Erdos132.NineQuartetCensus.Binding85.geometry585.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry585.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry585.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding85.geometry585.circles=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry585.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry585.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding85.row585_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row585 Erdos132.IntegralProjection.Page28.model585 Erdos132.IntegralProjection.Page28.old585 Erdos132.IntegralAnchor.Page85.row585 Erdos132.NineQuartetCensus.Binding85.geometry585
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page28.row585_consistent (by decide)
    Erdos132.NineProjective.Page42.row585_checked Erdos132.IntegralProjection.Page28.row585_checked
    align Erdos132.NineQuartetCensus.Page85.row585 Erdos132.NineQuartetCensus.Binding85.labels585 geometry counts Erdos132.NineQuartetCensus.Page85.row585_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row585_three

theorem row586_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6dae96dd3417400c036221c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row586.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower85.row586_checked
  have info : Erdos132.NineQuartetCensus.Binding85.geometry586.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry586.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry586.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding85.geometry586.circles=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry586.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding85.geometry586.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding85.row586_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row586 Erdos132.IntegralProjection.Page28.model586 Erdos132.IntegralProjection.Page28.old586 Erdos132.IntegralAnchor.Page85.row586 Erdos132.NineQuartetCensus.Binding85.geometry586
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page28.row586_consistent (by decide)
    Erdos132.NineProjective.Page42.row586_checked Erdos132.IntegralProjection.Page28.row586_checked
    align Erdos132.NineQuartetCensus.Page85.row586 Erdos132.NineQuartetCensus.Binding85.labels586 geometry counts Erdos132.NineQuartetCensus.Page85.row586_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row586_three

end Erdos132.NineQuartetCensus.Physical85
