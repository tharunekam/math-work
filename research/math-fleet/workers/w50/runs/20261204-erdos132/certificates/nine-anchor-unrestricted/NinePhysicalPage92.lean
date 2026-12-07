import NineCoreRealization
import NineLowerPage92
import NineQuartetPage92
import IntegralBindingPage30

namespace Erdos132.NineQuartetCensus.Physical92
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row622_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x921b24aac2a532270d55146c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row622.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower92.row622_checked
  have info : Erdos132.NineQuartetCensus.Binding92.geometry622.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry622.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry622.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding92.geometry622.circles=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry622.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry622.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding92.row622_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row622 Erdos132.IntegralProjection.Page30.model622 Erdos132.IntegralProjection.Page30.old622 Erdos132.IntegralAnchor.Page92.row622 Erdos132.NineQuartetCensus.Binding92.geometry622
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page30.row622_consistent (by decide)
    Erdos132.NineProjective.Page46.row622_checked Erdos132.IntegralProjection.Page30.row622_checked
    align Erdos132.NineQuartetCensus.Page92.row622 Erdos132.NineQuartetCensus.Binding92.labels622 geometry counts Erdos132.NineQuartetCensus.Page92.row622_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row622_three

theorem row623_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d455255b152ac85456446c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row623.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower92.row623_checked
  have info : Erdos132.NineQuartetCensus.Binding92.geometry623.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry623.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry623.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding92.geometry623.circles=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry623.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry623.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding92.row623_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row623 Erdos132.IntegralProjection.Page30.model623 Erdos132.IntegralProjection.Page30.old623 Erdos132.IntegralAnchor.Page92.row623 Erdos132.NineQuartetCensus.Binding92.geometry623
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page30.row623_consistent (by decide)
    Erdos132.NineProjective.Page46.row623_checked Erdos132.IntegralProjection.Page30.row623_checked
    align Erdos132.NineQuartetCensus.Page92.row623 Erdos132.NineQuartetCensus.Binding92.labels623 geometry counts Erdos132.NineQuartetCensus.Page92.row623_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row623_three

theorem row624_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49205040882831445090c86c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row624.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower92.row624_checked
  have info : Erdos132.NineQuartetCensus.Binding92.geometry624.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry624.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry624.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding92.geometry624.circles=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry624.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry624.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding92.row624_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row624 Erdos132.IntegralProjection.Page30.model624 Erdos132.IntegralProjection.Page30.old624 Erdos132.IntegralAnchor.Page92.row624 Erdos132.NineQuartetCensus.Binding92.geometry624
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page30.row624_consistent (by decide)
    Erdos132.NineProjective.Page46.row624_checked Erdos132.IntegralProjection.Page30.row624_checked
    align Erdos132.NineQuartetCensus.Page92.row624 Erdos132.NineQuartetCensus.Binding92.labels624 geometry counts Erdos132.NineQuartetCensus.Page92.row624_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row624_three

theorem row625_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa6da288690283642a16e586c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row625.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower92.row625_checked
  have info : Erdos132.NineQuartetCensus.Binding92.geometry625.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry625.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry625.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding92.geometry625.circles=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry625.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry625.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding92.row625_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row625 Erdos132.IntegralProjection.Page30.model625 Erdos132.IntegralProjection.Page30.old625 Erdos132.IntegralAnchor.Page92.row625 Erdos132.NineQuartetCensus.Binding92.geometry625
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page30.row625_consistent (by decide)
    Erdos132.NineProjective.Page46.row625_checked Erdos132.IntegralProjection.Page30.row625_checked
    align Erdos132.NineQuartetCensus.Page92.row625 Erdos132.NineQuartetCensus.Binding92.labels625 geometry counts Erdos132.NineQuartetCensus.Page92.row625_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row625_three

theorem row626_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db75d61d0ed61a02b5620ac688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row626.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower92.row626_checked
  have info : Erdos132.NineQuartetCensus.Binding92.geometry626.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry626.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry626.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding92.geometry626.circles=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry626.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding92.geometry626.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding92.row626_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row626 Erdos132.IntegralProjection.Page30.model626 Erdos132.IntegralProjection.Page30.old626 Erdos132.IntegralAnchor.Page92.row626 Erdos132.NineQuartetCensus.Binding92.geometry626
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page30.row626_consistent (by decide)
    Erdos132.NineProjective.Page46.row626_checked Erdos132.IntegralProjection.Page30.row626_checked
    align Erdos132.NineQuartetCensus.Page92.row626 Erdos132.NineQuartetCensus.Binding92.labels626 geometry counts Erdos132.NineQuartetCensus.Page92.row626_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row626_three

end Erdos132.NineQuartetCensus.Physical92
