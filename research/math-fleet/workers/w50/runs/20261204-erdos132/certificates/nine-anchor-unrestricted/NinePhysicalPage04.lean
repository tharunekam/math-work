import NineCoreRealization
import NineLowerPage04
import NineQuartetPage04
import IntegralBindingPage01

namespace Erdos132.NineQuartetCensus.Physical04
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row35_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x42d0aa755acd6ac0ed4216d2240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row35.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower04.row35_checked
  have info : Erdos132.NineQuartetCensus.Binding04.geometry35.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry35.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry35.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding04.geometry35.circles=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry35.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry35.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding04.row35_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row35 Erdos132.IntegralProjection.Page01.model35 Erdos132.IntegralProjection.Page01.old35 Erdos132.IntegralAnchor.Page04.row35 Erdos132.NineQuartetCensus.Binding04.geometry35
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page01.row35_consistent (by decide)
    Erdos132.NineProjective.Page02.row35_checked Erdos132.IntegralProjection.Page01.row35_checked
    align Erdos132.NineQuartetCensus.Page04.row35 Erdos132.NineQuartetCensus.Binding04.labels35 geometry counts Erdos132.NineQuartetCensus.Page04.row35_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row35_three

theorem row36_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb40a9576aaca75c0d3a216d2240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row36.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower04.row36_checked
  have info : Erdos132.NineQuartetCensus.Binding04.geometry36.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry36.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry36.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding04.geometry36.circles=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry36.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry36.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding04.row36_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row36 Erdos132.IntegralProjection.Page01.model36 Erdos132.IntegralProjection.Page01.old36 Erdos132.IntegralAnchor.Page04.row36 Erdos132.NineQuartetCensus.Binding04.geometry36
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page01.row36_consistent (by decide)
    Erdos132.NineProjective.Page02.row36_checked Erdos132.IntegralProjection.Page01.row36_checked
    align Erdos132.NineQuartetCensus.Page04.row36 Erdos132.NineQuartetCensus.Binding04.labels36 geometry counts Erdos132.NineQuartetCensus.Page04.row36_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row36_three

theorem row40_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db69a71a8d435170aac88d2240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row40.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower04.row40_checked
  have info : Erdos132.NineQuartetCensus.Binding04.geometry40.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry40.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry40.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding04.geometry40.circles=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry40.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry40.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding04.row40_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row40 Erdos132.IntegralProjection.Page01.model40 Erdos132.IntegralProjection.Page01.old40 Erdos132.IntegralAnchor.Page04.row40 Erdos132.NineQuartetCensus.Binding04.geometry40
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page01.row40_consistent (by decide)
    Erdos132.NineProjective.Page02.row40_checked Erdos132.IntegralProjection.Page01.row40_checked
    align Erdos132.NineQuartetCensus.Page04.row40 Erdos132.NineQuartetCensus.Binding04.labels40 geometry counts Erdos132.NineQuartetCensus.Page04.row40_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row40_three

theorem row42_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92cb2112181c94ab21b508d2240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row42.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower04.row42_checked
  have info : Erdos132.NineQuartetCensus.Binding04.geometry42.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry42.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry42.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding04.geometry42.circles=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry42.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry42.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding04.row42_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row42 Erdos132.IntegralProjection.Page01.model42 Erdos132.IntegralProjection.Page01.old42 Erdos132.IntegralAnchor.Page04.row42 Erdos132.NineQuartetCensus.Binding04.geometry42
    ⟨1,2,54⟩ ⟨1,2,54⟩ _ Erdos132.IntegralReference.Page01.row42_consistent (by decide)
    Erdos132.NineProjective.Page02.row42_checked Erdos132.IntegralProjection.Page01.row42_checked
    align Erdos132.NineQuartetCensus.Page04.row42 Erdos132.NineQuartetCensus.Binding04.labels42 geometry counts Erdos132.NineQuartetCensus.Page04.row42_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row42_three

theorem row44_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da69969b09b6286cb118d2240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row44.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower04.row44_checked
  have info : Erdos132.NineQuartetCensus.Binding04.geometry44.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry44.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry44.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding04.geometry44.circles=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry44.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding04.geometry44.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding04.row44_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row44 Erdos132.IntegralProjection.Page01.model44 Erdos132.IntegralProjection.Page01.old44 Erdos132.IntegralAnchor.Page04.row44 Erdos132.NineQuartetCensus.Binding04.geometry44
    ⟨1,2,4410⟩ ⟨1,2,4410⟩ _ Erdos132.IntegralReference.Page01.row44_consistent (by decide)
    Erdos132.NineProjective.Page02.row44_checked Erdos132.IntegralProjection.Page01.row44_checked
    align Erdos132.NineQuartetCensus.Page04.row44 Erdos132.NineQuartetCensus.Binding04.labels44 geometry counts Erdos132.NineQuartetCensus.Page04.row44_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row44_three

end Erdos132.NineQuartetCensus.Physical04
