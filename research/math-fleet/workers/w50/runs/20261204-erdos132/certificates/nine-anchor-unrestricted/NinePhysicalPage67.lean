import NineCoreRealization
import NineLowerPage67
import NineQuartetPage67
import IntegralBindingPage22

namespace Erdos132.NineQuartetCensus.Physical67
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row464_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x30032816810c28ca80a2d2688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row464.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower67.row464_checked
  have info : Erdos132.NineQuartetCensus.Binding67.geometry464.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry464.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry464.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding67.geometry464.circles=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry464.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry464.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding67.row464_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row464 Erdos132.IntegralProjection.Page22.model464 Erdos132.IntegralProjection.Page22.old464 Erdos132.IntegralAnchor.Page67.row464 Erdos132.NineQuartetCensus.Binding67.geometry464
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page22.row464_consistent (by decide)
    Erdos132.NineProjective.Page33.row464_checked Erdos132.IntegralProjection.Page22.row464_checked
    align Erdos132.NineQuartetCensus.Page67.row464 Erdos132.NineQuartetCensus.Binding67.labels464 geometry counts Erdos132.NineQuartetCensus.Page67.row464_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row464_three

theorem row466_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x622008d30080d56616d44d2688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row466.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower67.row466_checked
  have info : Erdos132.NineQuartetCensus.Binding67.geometry466.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry466.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry466.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding67.geometry466.circles=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry466.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry466.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding67.row466_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row466 Erdos132.IntegralProjection.Page22.model466 Erdos132.IntegralProjection.Page22.old466 Erdos132.IntegralAnchor.Page67.row466 Erdos132.NineQuartetCensus.Binding67.geometry466
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page22.row466_consistent (by decide)
    Erdos132.NineProjective.Page33.row466_checked Erdos132.IntegralProjection.Page22.row466_checked
    align Erdos132.NineQuartetCensus.Page67.row466 Erdos132.NineQuartetCensus.Binding67.labels466 geometry counts Erdos132.NineQuartetCensus.Page67.row466_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row466_three

theorem row467_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6a60295844b402613248112688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row467.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower67.row467_checked
  have info : Erdos132.NineQuartetCensus.Binding67.geometry467.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry467.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry467.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding67.geometry467.circles=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry467.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry467.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding67.row467_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row467 Erdos132.IntegralProjection.Page22.model467 Erdos132.IntegralProjection.Page22.old467 Erdos132.IntegralAnchor.Page67.row467 Erdos132.NineQuartetCensus.Binding67.geometry467
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page22.row467_consistent (by decide)
    Erdos132.NineProjective.Page33.row467_checked Erdos132.IntegralProjection.Page22.row467_checked
    align Erdos132.NineQuartetCensus.Page67.row467 Erdos132.NineQuartetCensus.Binding67.labels467 geometry counts Erdos132.NineQuartetCensus.Page67.row467_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row467_three

theorem row468_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x91c32185a2a189aa5b8a9312688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row468.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower67.row468_checked
  have info : Erdos132.NineQuartetCensus.Binding67.geometry468.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry468.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry468.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding67.geometry468.circles=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry468.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry468.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding67.row468_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row468 Erdos132.IntegralProjection.Page22.model468 Erdos132.IntegralProjection.Page22.old468 Erdos132.IntegralAnchor.Page67.row468 Erdos132.NineQuartetCensus.Binding67.geometry468
    ⟨1,2,630⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page22.row468_consistent (by decide)
    Erdos132.NineProjective.Page33.row468_checked Erdos132.IntegralProjection.Page22.row468_checked
    align Erdos132.NineQuartetCensus.Page67.row468 Erdos132.NineQuartetCensus.Binding67.labels468 geometry counts Erdos132.NineQuartetCensus.Page67.row468_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row468_three

theorem row473_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90472461c4a3022a2c68a09a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page33.row473.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower67.row473_checked
  have info : Erdos132.NineQuartetCensus.Binding67.geometry473.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry473.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry473.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding67.geometry473.circles=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry473.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding67.geometry473.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding67.row473_checked
  exact realized_nine_core Erdos132.NineProjective.Page33.row473 Erdos132.IntegralProjection.Page22.model473 Erdos132.IntegralProjection.Page22.old473 Erdos132.IntegralAnchor.Page67.row473 Erdos132.NineQuartetCensus.Binding67.geometry473
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page22.row473_consistent (by decide)
    Erdos132.NineProjective.Page33.row473_checked Erdos132.IntegralProjection.Page22.row473_checked
    align Erdos132.NineQuartetCensus.Page67.row473 Erdos132.NineQuartetCensus.Binding67.labels473 geometry counts Erdos132.NineQuartetCensus.Page67.row473_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row473_three

end Erdos132.NineQuartetCensus.Physical67
