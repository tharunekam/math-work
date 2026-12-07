import NineCoreRealization
import NineLowerPage50
import NineQuartetPage50
import IntegralBindingPage16

namespace Erdos132.NineQuartetCensus.Physical50
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row354_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa38290182d40ca0218cc0d1488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row354.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower50.row354_checked
  have info : Erdos132.NineQuartetCensus.Binding50.geometry354.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry354.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry354.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding50.geometry354.circles=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry354.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry354.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding50.row354_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row354 Erdos132.IntegralProjection.Page16.model354 Erdos132.IntegralProjection.Page16.old354 Erdos132.IntegralAnchor.Page50.row354 Erdos132.NineQuartetCensus.Binding50.geometry354
    ⟨1,2,7131840⟩ ⟨1,2,7131840⟩ _ Erdos132.IntegralReference.Page16.row354_consistent (by decide)
    Erdos132.NineProjective.Page25.row354_checked Erdos132.IntegralProjection.Page16.row354_checked
    align Erdos132.NineQuartetCensus.Page50.row354 Erdos132.NineQuartetCensus.Binding50.labels354 geometry counts Erdos132.NineQuartetCensus.Page50.row354_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row354_three

theorem row355_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x849b2991554d48d8e244a8d1488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row355.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower50.row355_checked
  have info : Erdos132.NineQuartetCensus.Binding50.geometry355.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry355.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry355.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding50.geometry355.circles=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry355.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry355.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding50.row355_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row355 Erdos132.IntegralProjection.Page16.model355 Erdos132.IntegralProjection.Page16.old355 Erdos132.IntegralAnchor.Page50.row355 Erdos132.NineQuartetCensus.Binding50.geometry355
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page16.row355_consistent (by decide)
    Erdos132.NineProjective.Page25.row355_checked Erdos132.IntegralProjection.Page16.row355_checked
    align Erdos132.NineQuartetCensus.Page50.row355 Erdos132.NineQuartetCensus.Binding50.labels355 geometry counts Erdos132.NineQuartetCensus.Page50.row355_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row355_three

theorem row357_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x71295c3219550a9a6da946d9488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row357.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower50.row357_checked
  have info : Erdos132.NineQuartetCensus.Binding50.geometry357.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry357.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry357.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding50.geometry357.circles=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry357.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry357.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding50.row357_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row357 Erdos132.IntegralProjection.Page16.model357 Erdos132.IntegralProjection.Page16.old357 Erdos132.IntegralAnchor.Page50.row357 Erdos132.NineQuartetCensus.Binding50.geometry357
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page16.row357_consistent (by decide)
    Erdos132.NineProjective.Page25.row357_checked Erdos132.IntegralProjection.Page16.row357_checked
    align Erdos132.NineQuartetCensus.Page50.row357 Erdos132.NineQuartetCensus.Binding50.labels357 geometry counts Erdos132.NineQuartetCensus.Page50.row357_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row357_three

theorem row360_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4c07200080a0283a148d365a488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row360.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower50.row360_checked
  have info : Erdos132.NineQuartetCensus.Binding50.geometry360.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry360.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry360.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding50.geometry360.circles=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry360.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry360.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding50.row360_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row360 Erdos132.IntegralProjection.Page16.model360 Erdos132.IntegralProjection.Page16.old360 Erdos132.IntegralAnchor.Page50.row360 Erdos132.NineQuartetCensus.Binding50.geometry360
    ⟨1,3,270⟩ ⟨1,3,270⟩ _ Erdos132.IntegralReference.Page16.row360_consistent (by decide)
    Erdos132.NineProjective.Page25.row360_checked Erdos132.IntegralProjection.Page16.row360_checked
    align Erdos132.NineQuartetCensus.Page50.row360 Erdos132.NineQuartetCensus.Binding50.labels360 geometry counts Erdos132.NineQuartetCensus.Page50.row360_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row360_three

theorem row361_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xc96120004a0123b1c64c69a488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row361.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower50.row361_checked
  have info : Erdos132.NineQuartetCensus.Binding50.geometry361.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry361.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry361.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding50.geometry361.circles=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry361.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding50.geometry361.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding50.row361_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row361 Erdos132.IntegralProjection.Page16.model361 Erdos132.IntegralProjection.Page16.old361 Erdos132.IntegralAnchor.Page50.row361 Erdos132.NineQuartetCensus.Binding50.geometry361
    ⟨1,2,273513240⟩ ⟨1,2,273513240⟩ _ Erdos132.IntegralReference.Page16.row361_consistent (by decide)
    Erdos132.NineProjective.Page25.row361_checked Erdos132.IntegralProjection.Page16.row361_checked
    align Erdos132.NineQuartetCensus.Page50.row361 Erdos132.NineQuartetCensus.Binding50.labels361 geometry counts Erdos132.NineQuartetCensus.Page50.row361_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row361_three

end Erdos132.NineQuartetCensus.Physical50
