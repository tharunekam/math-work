import NineCoreRealization
import NineLowerPage16
import NineQuartetPage16
import IntegralBindingPage05

namespace Erdos132.NineQuartetCensus.Physical16
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row138_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db65a2594d96d00a80cc298408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row138.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower16.row138_checked
  have info : Erdos132.NineQuartetCensus.Binding16.geometry138.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry138.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry138.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding16.geometry138.circles=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry138.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry138.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding16.row138_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row138 Erdos132.IntegralProjection.Page05.model138 Erdos132.IntegralProjection.Page05.old138 Erdos132.IntegralAnchor.Page16.row138 Erdos132.NineQuartetCensus.Binding16.geometry138
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page05.row138_consistent (by decide)
    Erdos132.NineProjective.Page08.row138_checked Erdos132.IntegralProjection.Page05.row138_checked
    align Erdos132.NineQuartetCensus.Page16.row138 Erdos132.NineQuartetCensus.Binding16.labels138 geometry counts Erdos132.NineQuartetCensus.Page16.row138_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row138_three

theorem row139_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6e36dd71bb21282250443241408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row139.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower16.row139_checked
  have info : Erdos132.NineQuartetCensus.Binding16.geometry139.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry139.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry139.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding16.geometry139.circles=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry139.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry139.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding16.row139_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row139 Erdos132.IntegralProjection.Page05.model139 Erdos132.IntegralProjection.Page05.old139 Erdos132.IntegralAnchor.Page16.row139 Erdos132.NineQuartetCensus.Binding16.geometry139
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page05.row139_consistent (by decide)
    Erdos132.NineProjective.Page08.row139_checked Erdos132.IntegralProjection.Page05.row139_checked
    align Erdos132.NineQuartetCensus.Page16.row139 Erdos132.NineQuartetCensus.Binding16.labels139 geometry counts Erdos132.NineQuartetCensus.Page16.row139_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row139_three

theorem row140_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6e36dd71bb2040840a443011408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row140.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower16.row140_checked
  have info : Erdos132.NineQuartetCensus.Binding16.geometry140.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry140.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry140.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding16.geometry140.circles=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry140.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry140.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding16.row140_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row140 Erdos132.IntegralProjection.Page05.model140 Erdos132.IntegralProjection.Page05.old140 Erdos132.IntegralAnchor.Page16.row140 Erdos132.NineQuartetCensus.Binding16.geometry140
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page05.row140_consistent (by decide)
    Erdos132.NineProjective.Page08.row140_checked Erdos132.IntegralProjection.Page05.row140_checked
    align Erdos132.NineQuartetCensus.Page16.row140 Erdos132.NineQuartetCensus.Binding16.labels140 geometry counts Erdos132.NineQuartetCensus.Page16.row140_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row140_three

theorem row141_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49154d4912da344451443251408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row141.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower16.row141_checked
  have info : Erdos132.NineQuartetCensus.Binding16.geometry141.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry141.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry141.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding16.geometry141.circles=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry141.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry141.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding16.row141_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row141 Erdos132.IntegralProjection.Page05.model141 Erdos132.IntegralProjection.Page05.old141 Erdos132.IntegralAnchor.Page16.row141 Erdos132.NineQuartetCensus.Binding16.geometry141
    ⟨1,2,1716⟩ ⟨1,2,1716⟩ _ Erdos132.IntegralReference.Page05.row141_consistent (by decide)
    Erdos132.NineProjective.Page08.row141_checked Erdos132.IntegralProjection.Page05.row141_checked
    align Erdos132.NineQuartetCensus.Page16.row141 Erdos132.NineQuartetCensus.Binding16.labels141 geometry counts Erdos132.NineQuartetCensus.Page16.row141_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row141_three

theorem row142_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92500511a2cb29a65a4c1459408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row142.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower16.row142_checked
  have info : Erdos132.NineQuartetCensus.Binding16.geometry142.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry142.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry142.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding16.geometry142.circles=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry142.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding16.geometry142.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding16.row142_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row142 Erdos132.IntegralProjection.Page05.model142 Erdos132.IntegralProjection.Page05.old142 Erdos132.IntegralAnchor.Page16.row142 Erdos132.NineQuartetCensus.Binding16.geometry142
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page05.row142_consistent (by decide)
    Erdos132.NineProjective.Page08.row142_checked Erdos132.IntegralProjection.Page05.row142_checked
    align Erdos132.NineQuartetCensus.Page16.row142 Erdos132.NineQuartetCensus.Binding16.labels142 geometry counts Erdos132.NineQuartetCensus.Page16.row142_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row142_three

end Erdos132.NineQuartetCensus.Physical16
