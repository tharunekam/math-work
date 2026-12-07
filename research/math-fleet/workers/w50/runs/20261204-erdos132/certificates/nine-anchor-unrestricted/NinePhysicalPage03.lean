import NineCoreRealization
import NineLowerPage03
import NineQuartetPage03
import IntegralBindingPage01

namespace Erdos132.NineQuartetCensus.Physical03
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row25_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db7503108482826084d1009240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row25.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower03.row25_checked
  have info : Erdos132.NineQuartetCensus.Binding03.geometry25.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry25.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry25.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding03.geometry25.circles=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry25.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry25.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding03.row25_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row25 Erdos132.IntegralProjection.Page01.model25 Erdos132.IntegralProjection.Page01.old25 Erdos132.IntegralAnchor.Page03.row25 Erdos132.NineQuartetCensus.Binding03.geometry25
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page01.row25_consistent (by decide)
    Erdos132.NineProjective.Page01.row25_checked Erdos132.IntegralProjection.Page01.row25_checked
    align Erdos132.NineQuartetCensus.Page03.row25 Erdos132.NineQuartetCensus.Binding03.labels25 geometry counts Erdos132.NineQuartetCensus.Page03.row25_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row25_three

theorem row27_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d36d06530616156434ec691240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row27.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower03.row27_checked
  have info : Erdos132.NineQuartetCensus.Binding03.geometry27.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry27.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry27.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding03.geometry27.circles=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry27.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry27.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding03.row27_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row27 Erdos132.IntegralProjection.Page01.model27 Erdos132.IntegralProjection.Page01.old27 Erdos132.IntegralAnchor.Page03.row27 Erdos132.NineQuartetCensus.Binding03.geometry27
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page01.row27_consistent (by decide)
    Erdos132.NineProjective.Page01.row27_checked Erdos132.IntegralProjection.Page01.row27_checked
    align Erdos132.NineQuartetCensus.Page03.row27 Erdos132.NineQuartetCensus.Binding03.labels27 geometry counts Erdos132.NineQuartetCensus.Page03.row27_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row27_three

theorem row28_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4925144da90b88c6633548ca240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row28.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower03.row28_checked
  have info : Erdos132.NineQuartetCensus.Binding03.geometry28.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry28.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry28.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding03.geometry28.circles=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry28.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry28.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding03.row28_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row28 Erdos132.IntegralProjection.Page01.model28 Erdos132.IntegralProjection.Page01.old28 Erdos132.IntegralAnchor.Page03.row28 Erdos132.NineQuartetCensus.Binding03.geometry28
    ⟨1,2,8820⟩ ⟨1,2,8820⟩ _ Erdos132.IntegralReference.Page01.row28_consistent (by decide)
    Erdos132.NineProjective.Page01.row28_checked Erdos132.IntegralProjection.Page01.row28_checked
    align Erdos132.NineQuartetCensus.Page03.row28 Erdos132.NineQuartetCensus.Binding03.labels28 geometry counts Erdos132.NineQuartetCensus.Page03.row28_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row28_three

theorem row29_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db76232285200b28105a012240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row29.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower03.row29_checked
  have info : Erdos132.NineQuartetCensus.Binding03.geometry29.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry29.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry29.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding03.geometry29.circles=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry29.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry29.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding03.row29_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row29 Erdos132.IntegralProjection.Page01.model29 Erdos132.IntegralProjection.Page01.old29 Erdos132.IntegralAnchor.Page03.row29 Erdos132.NineQuartetCensus.Binding03.geometry29
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page01.row29_consistent (by decide)
    Erdos132.NineProjective.Page01.row29_checked Erdos132.IntegralProjection.Page01.row29_checked
    align Erdos132.NineQuartetCensus.Page03.row29 Erdos132.NineQuartetCensus.Binding03.labels29 geometry counts Erdos132.NineQuartetCensus.Page03.row29_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row29_three

theorem row30_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da69169a084cd4116ac0d2240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row30.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower03.row30_checked
  have info : Erdos132.NineQuartetCensus.Binding03.geometry30.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry30.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry30.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding03.geometry30.circles=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry30.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding03.geometry30.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding03.row30_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row30 Erdos132.IntegralProjection.Page01.model30 Erdos132.IntegralProjection.Page01.old30 Erdos132.IntegralAnchor.Page03.row30 Erdos132.NineQuartetCensus.Binding03.geometry30
    ⟨1,2,120⟩ ⟨1,2,120⟩ _ Erdos132.IntegralReference.Page01.row30_consistent (by decide)
    Erdos132.NineProjective.Page01.row30_checked Erdos132.IntegralProjection.Page01.row30_checked
    align Erdos132.NineQuartetCensus.Page03.row30 Erdos132.NineQuartetCensus.Binding03.labels30 geometry counts Erdos132.NineQuartetCensus.Page03.row30_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row30_three

end Erdos132.NineQuartetCensus.Physical03
