import NineCoreRealization
import NineLowerPage58
import NineQuartetPage58
import IntegralBindingPage19

namespace Erdos132.NineQuartetCensus.Physical58
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row406_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9148208906c366a8d52e0508688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row406.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower58.row406_checked
  have info : Erdos132.NineQuartetCensus.Binding58.geometry406.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry406.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry406.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding58.geometry406.circles=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry406.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry406.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding58.row406_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row406 Erdos132.IntegralProjection.Page19.model406 Erdos132.IntegralProjection.Page19.old406 Erdos132.IntegralAnchor.Page58.row406 Erdos132.NineQuartetCensus.Binding58.geometry406
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page19.row406_consistent (by decide)
    Erdos132.NineProjective.Page29.row406_checked Erdos132.IntegralProjection.Page19.row406_checked
    align Erdos132.NineQuartetCensus.Page58.row406 Erdos132.NineQuartetCensus.Binding58.labels406 geometry counts Erdos132.NineQuartetCensus.Page58.row406_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row406_three

theorem row407_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x922964b4550142092c08b210688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row407.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower58.row407_checked
  have info : Erdos132.NineQuartetCensus.Binding58.geometry407.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry407.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry407.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding58.geometry407.circles=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry407.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry407.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding58.row407_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row407 Erdos132.IntegralProjection.Page19.model407 Erdos132.IntegralProjection.Page19.old407 Erdos132.IntegralAnchor.Page58.row407 Erdos132.NineQuartetCensus.Binding58.geometry407
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page19.row407_consistent (by decide)
    Erdos132.NineProjective.Page29.row407_checked Erdos132.IntegralProjection.Page19.row407_checked
    align Erdos132.NineQuartetCensus.Page58.row407 Erdos132.NineQuartetCensus.Binding58.labels407 geometry counts Erdos132.NineQuartetCensus.Page58.row407_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row407_three

theorem row409_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa2db6d82852cb4056202b890688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row409.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower58.row409_checked
  have info : Erdos132.NineQuartetCensus.Binding58.geometry409.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry409.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry409.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding58.geometry409.circles=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry409.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry409.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding58.row409_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row409 Erdos132.IntegralProjection.Page19.model409 Erdos132.IntegralProjection.Page19.old409 Erdos132.IntegralAnchor.Page58.row409 Erdos132.NineQuartetCensus.Binding58.geometry409
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page19.row409_consistent (by decide)
    Erdos132.NineProjective.Page29.row409_checked Erdos132.IntegralProjection.Page19.row409_checked
    align Erdos132.NineQuartetCensus.Page58.row409 Erdos132.NineQuartetCensus.Binding58.labels409 geometry counts Erdos132.NineQuartetCensus.Page58.row409_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row409_three

theorem row410_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9240a21140e851a6c3a61418688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row410.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower58.row410_checked
  have info : Erdos132.NineQuartetCensus.Binding58.geometry410.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry410.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry410.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding58.geometry410.circles=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry410.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry410.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding58.row410_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row410 Erdos132.IntegralProjection.Page19.model410 Erdos132.IntegralProjection.Page19.old410 Erdos132.IntegralAnchor.Page58.row410 Erdos132.NineQuartetCensus.Binding58.geometry410
    ⟨1,2,8820⟩ ⟨1,2,8820⟩ _ Erdos132.IntegralReference.Page19.row410_consistent (by decide)
    Erdos132.NineProjective.Page29.row410_checked Erdos132.IntegralProjection.Page19.row410_checked
    align Erdos132.NineQuartetCensus.Page58.row410 Erdos132.NineQuartetCensus.Binding58.labels410 geometry counts Erdos132.NineQuartetCensus.Page58.row410_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row410_three

theorem row411_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90c12402d865961a2060a020688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page29.row411.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower58.row411_checked
  have info : Erdos132.NineQuartetCensus.Binding58.geometry411.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry411.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry411.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding58.geometry411.circles=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry411.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding58.geometry411.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding58.row411_checked
  exact realized_nine_core Erdos132.NineProjective.Page29.row411 Erdos132.IntegralProjection.Page19.model411 Erdos132.IntegralProjection.Page19.old411 Erdos132.IntegralAnchor.Page58.row411 Erdos132.NineQuartetCensus.Binding58.geometry411
    ⟨1,2,24⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page19.row411_consistent (by decide)
    Erdos132.NineProjective.Page29.row411_checked Erdos132.IntegralProjection.Page19.row411_checked
    align Erdos132.NineQuartetCensus.Page58.row411 Erdos132.NineQuartetCensus.Binding58.labels411 geometry counts Erdos132.NineQuartetCensus.Page58.row411_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row411_three

end Erdos132.NineQuartetCensus.Physical58
