import NineCoreRealization
import NineLowerPage70
import NineQuartetPage70
import IntegralBindingPage23

namespace Erdos132.NineQuartetCensus.Physical70
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row487_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6daaaa284aab40613b1b0e2688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row487.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower70.row487_checked
  have info : Erdos132.NineQuartetCensus.Binding70.geometry487.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry487.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry487.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding70.geometry487.circles=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry487.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry487.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding70.row487_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row487 Erdos132.IntegralProjection.Page23.model487 Erdos132.IntegralProjection.Page23.old487 Erdos132.IntegralAnchor.Page70.row487 Erdos132.NineQuartetCensus.Binding70.geometry487
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page23.row487_consistent (by decide)
    Erdos132.NineProjective.Page35.row487_checked Erdos132.IntegralProjection.Page23.row487_checked
    align Erdos132.NineQuartetCensus.Page70.row487 Erdos132.NineQuartetCensus.Binding70.labels487 geometry counts Erdos132.NineQuartetCensus.Page70.row487_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row487_three

theorem row488_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da9516849a15c02366b0e2688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row488.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower70.row488_checked
  have info : Erdos132.NineQuartetCensus.Binding70.geometry488.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry488.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry488.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding70.geometry488.circles=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry488.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry488.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding70.row488_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row488 Erdos132.IntegralProjection.Page23.model488 Erdos132.IntegralProjection.Page23.old488 Erdos132.IntegralAnchor.Page70.row488 Erdos132.NineQuartetCensus.Binding70.geometry488
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page23.row488_consistent (by decide)
    Erdos132.NineProjective.Page35.row488_checked Erdos132.IntegralProjection.Page23.row488_checked
    align Erdos132.NineQuartetCensus.Page70.row488 Erdos132.NineQuartetCensus.Binding70.labels488 geometry counts Erdos132.NineQuartetCensus.Page70.row488_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row488_three

theorem row489_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8e48632614e191aacd88a2e2688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row489.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower70.row489_checked
  have info : Erdos132.NineQuartetCensus.Binding70.geometry489.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry489.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry489.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding70.geometry489.circles=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry489.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry489.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding70.row489_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row489 Erdos132.IntegralProjection.Page23.model489 Erdos132.IntegralProjection.Page23.old489 Erdos132.IntegralAnchor.Page70.row489 Erdos132.NineQuartetCensus.Binding70.geometry489
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page23.row489_consistent (by decide)
    Erdos132.NineProjective.Page35.row489_checked Erdos132.IntegralProjection.Page23.row489_checked
    align Erdos132.NineQuartetCensus.Page70.row489 Erdos132.NineQuartetCensus.Binding70.labels489 geometry counts Erdos132.NineQuartetCensus.Page70.row489_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row489_three

theorem row490_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24928a34d48aacba89b5cae2688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row490.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower70.row490_checked
  have info : Erdos132.NineQuartetCensus.Binding70.geometry490.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry490.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry490.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding70.geometry490.circles=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry490.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry490.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding70.row490_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row490 Erdos132.IntegralProjection.Page23.model490 Erdos132.IntegralProjection.Page23.old490 Erdos132.IntegralAnchor.Page70.row490 Erdos132.NineQuartetCensus.Binding70.geometry490
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page23.row490_consistent (by decide)
    Erdos132.NineProjective.Page35.row490_checked Erdos132.IntegralProjection.Page23.row490_checked
    align Erdos132.NineQuartetCensus.Page70.row490 Erdos132.NineQuartetCensus.Binding70.labels490 geometry counts Erdos132.NineQuartetCensus.Page70.row490_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row490_three

theorem row491_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9241221240806a46226e5122688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row491.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower70.row491_checked
  have info : Erdos132.NineQuartetCensus.Binding70.geometry491.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry491.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry491.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding70.geometry491.circles=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry491.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding70.geometry491.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding70.row491_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row491 Erdos132.IntegralProjection.Page23.model491 Erdos132.IntegralProjection.Page23.old491 Erdos132.IntegralAnchor.Page70.row491 Erdos132.NineQuartetCensus.Binding70.geometry491
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page23.row491_consistent (by decide)
    Erdos132.NineProjective.Page35.row491_checked Erdos132.IntegralProjection.Page23.row491_checked
    align Erdos132.NineQuartetCensus.Page70.row491 Erdos132.NineQuartetCensus.Binding70.labels491 geometry counts Erdos132.NineQuartetCensus.Page70.row491_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row491_three

end Erdos132.NineQuartetCensus.Physical70
