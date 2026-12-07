import NineCoreRealization
import NineLowerPage93
import NineQuartetPage93
import IntegralBindingPage31

namespace Erdos132.NineQuartetCensus.Physical93
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row627_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6daaa36aa51a948a43482ac688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row627.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower93.row627_checked
  have info : Erdos132.NineQuartetCensus.Binding93.geometry627.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry627.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry627.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding93.geometry627.circles=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry627.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry627.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding93.row627_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row627 Erdos132.IntegralProjection.Page31.model627 Erdos132.IntegralProjection.Page31.old627 Erdos132.IntegralAnchor.Page93.row627 Erdos132.NineQuartetCensus.Binding93.geometry627
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page31.row627_consistent (by decide)
    Erdos132.NineProjective.Page46.row627_checked Erdos132.IntegralProjection.Page31.row627_checked
    align Erdos132.NineQuartetCensus.Page93.row627 Erdos132.NineQuartetCensus.Binding93.labels627 geometry counts Erdos132.NineQuartetCensus.Page93.row627_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row627_three

theorem row628_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d32d391a4c972b88b3642ac688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row628.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower93.row628_checked
  have info : Erdos132.NineQuartetCensus.Binding93.geometry628.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry628.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry628.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding93.geometry628.circles=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry628.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry628.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding93.row628_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row628 Erdos132.IntegralProjection.Page31.model628 Erdos132.IntegralProjection.Page31.old628 Erdos132.IntegralAnchor.Page93.row628 Erdos132.NineQuartetCensus.Binding93.geometry628
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page31.row628_consistent (by decide)
    Erdos132.NineProjective.Page46.row628_checked Erdos132.IntegralProjection.Page31.row628_checked
    align Erdos132.NineQuartetCensus.Page93.row628 Erdos132.NineQuartetCensus.Binding93.labels628 geometry counts Erdos132.NineQuartetCensus.Page93.row628_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row628_three

theorem row629_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb5ba1d4eaa0272801c54c6ac688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row629.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower93.row629_checked
  have info : Erdos132.NineQuartetCensus.Binding93.geometry629.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry629.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry629.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding93.geometry629.circles=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry629.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry629.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding93.row629_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row629 Erdos132.IntegralProjection.Page31.model629 Erdos132.IntegralProjection.Page31.old629 Erdos132.IntegralAnchor.Page93.row629 Erdos132.NineQuartetCensus.Binding93.geometry629
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page31.row629_consistent (by decide)
    Erdos132.NineProjective.Page46.row629_checked Erdos132.IntegralProjection.Page31.row629_checked
    align Erdos132.NineQuartetCensus.Page93.row629 Erdos132.NineQuartetCensus.Binding93.labels629 geometry counts Erdos132.NineQuartetCensus.Page93.row629_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row629_three

theorem row631_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb52a2d028b10b2a612b2012c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row631.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower93.row631_checked
  have info : Erdos132.NineQuartetCensus.Binding93.geometry631.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry631.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry631.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding93.geometry631.circles=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry631.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry631.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding93.row631_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row631 Erdos132.IntegralProjection.Page31.model631 Erdos132.IntegralProjection.Page31.old631 Erdos132.IntegralAnchor.Page93.row631 Erdos132.NineQuartetCensus.Binding93.geometry631
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page31.row631_consistent (by decide)
    Erdos132.NineProjective.Page46.row631_checked Erdos132.IntegralProjection.Page31.row631_checked
    align Erdos132.NineQuartetCensus.Page93.row631 Erdos132.NineQuartetCensus.Binding93.labels631 geometry counts Erdos132.NineQuartetCensus.Page93.row631_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row631_three

theorem row632_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4d96d821a2ca6882c70a12c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page46.row632.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower93.row632_checked
  have info : Erdos132.NineQuartetCensus.Binding93.geometry632.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry632.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry632.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding93.geometry632.circles=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry632.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding93.geometry632.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding93.row632_checked
  exact realized_nine_core Erdos132.NineProjective.Page46.row632 Erdos132.IntegralProjection.Page31.model632 Erdos132.IntegralProjection.Page31.old632 Erdos132.IntegralAnchor.Page93.row632 Erdos132.NineQuartetCensus.Binding93.geometry632
    ⟨1,2,6⟩ ⟨1,2,6⟩ _ Erdos132.IntegralReference.Page31.row632_consistent (by decide)
    Erdos132.NineProjective.Page46.row632_checked Erdos132.IntegralProjection.Page31.row632_checked
    align Erdos132.NineQuartetCensus.Page93.row632 Erdos132.NineQuartetCensus.Binding93.labels632 geometry counts Erdos132.NineQuartetCensus.Page93.row632_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row632_three

end Erdos132.NineQuartetCensus.Physical93
