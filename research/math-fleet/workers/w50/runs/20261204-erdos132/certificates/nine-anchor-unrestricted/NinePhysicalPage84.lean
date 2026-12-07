import NineCoreRealization
import NineLowerPage84
import NineQuartetPage84
import IntegralBindingPage28

namespace Erdos132.NineQuartetCensus.Physical84
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row576_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24a31aa6550b12a262b15ad4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row576.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower84.row576_checked
  have info : Erdos132.NineQuartetCensus.Binding84.geometry576.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry576.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry576.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding84.geometry576.circles=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry576.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry576.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding84.row576_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row576 Erdos132.IntegralProjection.Page28.model576 Erdos132.IntegralProjection.Page28.old576 Erdos132.IntegralAnchor.Page84.row576 Erdos132.NineQuartetCensus.Binding84.geometry576
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page28.row576_consistent (by decide)
    Erdos132.NineProjective.Page42.row576_checked Erdos132.IntegralProjection.Page28.row576_checked
    align Erdos132.NineQuartetCensus.Page84.row576 Erdos132.NineQuartetCensus.Binding84.labels576 geometry counts Erdos132.NineQuartetCensus.Page84.row576_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row576_three

theorem row577_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6da6da75d51d69c12a70ab14688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row577.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower84.row577_checked
  have info : Erdos132.NineQuartetCensus.Binding84.geometry577.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry577.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry577.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding84.geometry577.circles=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry577.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry577.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding84.row577_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row577 Erdos132.IntegralProjection.Page28.model577 Erdos132.IntegralProjection.Page28.old577 Erdos132.IntegralAnchor.Page84.row577 Erdos132.NineQuartetCensus.Binding84.geometry577
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page28.row577_consistent (by decide)
    Erdos132.NineProjective.Page42.row577_checked Erdos132.IntegralProjection.Page28.row577_checked
    align Erdos132.NineQuartetCensus.Page84.row577 Erdos132.NineQuartetCensus.Binding84.labels577 geometry counts Erdos132.NineQuartetCensus.Page84.row577_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row577_three

theorem row579_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db75d69d4ed6d28ac66cb14688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row579.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower84.row579_checked
  have info : Erdos132.NineQuartetCensus.Binding84.geometry579.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry579.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry579.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding84.geometry579.circles=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry579.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry579.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding84.row579_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row579 Erdos132.IntegralProjection.Page28.model579 Erdos132.IntegralProjection.Page28.old579 Erdos132.IntegralAnchor.Page84.row579 Erdos132.NineQuartetCensus.Binding84.geometry579
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page28.row579_consistent (by decide)
    Erdos132.NineProjective.Page42.row579_checked Erdos132.IntegralProjection.Page28.row579_checked
    align Erdos132.NineQuartetCensus.Page84.row579 Erdos132.NineQuartetCensus.Binding84.labels579 geometry counts Erdos132.NineQuartetCensus.Page84.row579_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row579_three

theorem row580_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1244e211c0ab92a6036a2154688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row580.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower84.row580_checked
  have info : Erdos132.NineQuartetCensus.Binding84.geometry580.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry580.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry580.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding84.geometry580.circles=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry580.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry580.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding84.row580_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row580 Erdos132.IntegralProjection.Page28.model580 Erdos132.IntegralProjection.Page28.old580 Erdos132.IntegralAnchor.Page84.row580 Erdos132.NineQuartetCensus.Binding84.geometry580
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page28.row580_consistent (by decide)
    Erdos132.NineProjective.Page42.row580_checked Erdos132.IntegralProjection.Page28.row580_checked
    align Erdos132.NineQuartetCensus.Page84.row580 Erdos132.NineQuartetCensus.Binding84.labels580 geometry counts Erdos132.NineQuartetCensus.Page84.row580_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row580_three

theorem row581_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92292456c51452d31530a354688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page42.row581.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower84.row581_checked
  have info : Erdos132.NineQuartetCensus.Binding84.geometry581.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry581.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry581.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding84.geometry581.circles=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry581.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding84.geometry581.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding84.row581_checked
  exact realized_nine_core Erdos132.NineProjective.Page42.row581 Erdos132.IntegralProjection.Page28.model581 Erdos132.IntegralProjection.Page28.old581 Erdos132.IntegralAnchor.Page84.row581 Erdos132.NineQuartetCensus.Binding84.geometry581
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page28.row581_consistent (by decide)
    Erdos132.NineProjective.Page42.row581_checked Erdos132.IntegralProjection.Page28.row581_checked
    align Erdos132.NineQuartetCensus.Page84.row581 Erdos132.NineQuartetCensus.Binding84.labels581 geometry counts Erdos132.NineQuartetCensus.Page84.row581_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row581_three

end Erdos132.NineQuartetCensus.Physical84
