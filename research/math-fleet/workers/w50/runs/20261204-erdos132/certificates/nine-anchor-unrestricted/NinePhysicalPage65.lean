import NineCoreRealization
import NineLowerPage65
import NineQuartetPage65
import IntegralBindingPage21

namespace Erdos132.NineQuartetCensus.Physical65
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row449_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x92045031411441411464a521688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row449.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower65.row449_checked
  have info : Erdos132.NineQuartetCensus.Binding65.geometry449.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry449.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry449.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding65.geometry449.circles=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry449.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry449.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding65.row449_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row449 Erdos132.IntegralProjection.Page21.model449 Erdos132.IntegralProjection.Page21.old449 Erdos132.IntegralAnchor.Page65.row449 Erdos132.NineQuartetCensus.Binding65.geometry449
    ⟨1,2,720⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page21.row449_consistent (by decide)
    Erdos132.NineProjective.Page32.row449_checked Erdos132.IntegralProjection.Page21.row449_checked
    align Erdos132.NineQuartetCensus.Page65.row449 Erdos132.NineQuartetCensus.Binding65.labels449 geometry counts Erdos132.NineQuartetCensus.Page65.row449_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row449_three

theorem row451_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x30095c52389d75041a09c602688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row451.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower65.row451_checked
  have info : Erdos132.NineQuartetCensus.Binding65.geometry451.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry451.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry451.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding65.geometry451.circles=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry451.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry451.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding65.row451_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row451 Erdos132.IntegralProjection.Page21.model451 Erdos132.IntegralProjection.Page21.old451 Erdos132.IntegralAnchor.Page65.row451 Erdos132.NineQuartetCensus.Binding65.geometry451
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page21.row451_consistent (by decide)
    Erdos132.NineProjective.Page32.row451_checked Erdos132.IntegralProjection.Page21.row451_checked
    align Erdos132.NineQuartetCensus.Page65.row451 Erdos132.NineQuartetCensus.Binding65.labels451 geometry counts Erdos132.NineQuartetCensus.Page65.row451_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row451_three

theorem row452_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x261a49b0268068200268a082688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row452.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower65.row452_checked
  have info : Erdos132.NineQuartetCensus.Binding65.geometry452.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry452.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry452.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding65.geometry452.circles=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry452.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry452.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding65.row452_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row452 Erdos132.IntegralProjection.Page21.model452 Erdos132.IntegralProjection.Page21.old452 Erdos132.IntegralAnchor.Page65.row452 Erdos132.NineQuartetCensus.Binding65.geometry452
    ⟨1,2,6⟩ ⟨1,2,12⟩ _ Erdos132.IntegralReference.Page21.row452_consistent (by decide)
    Erdos132.NineProjective.Page32.row452_checked Erdos132.IntegralProjection.Page21.row452_checked
    align Erdos132.NineQuartetCensus.Page65.row452 Erdos132.NineQuartetCensus.Binding65.labels452 geometry counts Erdos132.NineQuartetCensus.Page65.row452_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row452_three

theorem row454_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x241a49a01aad44454048d502688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row454.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower65.row454_checked
  have info : Erdos132.NineQuartetCensus.Binding65.geometry454.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry454.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry454.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding65.geometry454.circles=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry454.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry454.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding65.row454_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row454 Erdos132.IntegralProjection.Page21.model454 Erdos132.IntegralProjection.Page21.old454 Erdos132.IntegralAnchor.Page65.row454 Erdos132.NineQuartetCensus.Binding65.geometry454
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page21.row454_consistent (by decide)
    Erdos132.NineProjective.Page32.row454_checked Erdos132.IntegralProjection.Page21.row454_checked
    align Erdos132.NineQuartetCensus.Page65.row454 Erdos132.NineQuartetCensus.Binding65.labels454 geometry counts Erdos132.NineQuartetCensus.Page65.row454_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row454_three

theorem row455_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x471940088a2c0b1a6a164a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row455.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower65.row455_checked
  have info : Erdos132.NineQuartetCensus.Binding65.geometry455.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry455.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry455.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding65.geometry455.circles=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry455.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding65.geometry455.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding65.row455_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row455 Erdos132.IntegralProjection.Page21.model455 Erdos132.IntegralProjection.Page21.old455 Erdos132.IntegralAnchor.Page65.row455 Erdos132.NineQuartetCensus.Binding65.geometry455
    ⟨1,2,8976⟩ ⟨1,2,8976⟩ _ Erdos132.IntegralReference.Page21.row455_consistent (by decide)
    Erdos132.NineProjective.Page32.row455_checked Erdos132.IntegralProjection.Page21.row455_checked
    align Erdos132.NineQuartetCensus.Page65.row455 Erdos132.NineQuartetCensus.Binding65.labels455 geometry counts Erdos132.NineQuartetCensus.Page65.row455_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row455_three

end Erdos132.NineQuartetCensus.Physical65
