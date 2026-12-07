import NineCoreRealization
import NineLowerPage38
import NineQuartetPage38
import IntegralBindingPage12

namespace Erdos132.NineQuartetCensus.Physical38
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row279_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6ebadba5972b66c00b0ca0cb088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row279.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower38.row279_checked
  have info : Erdos132.NineQuartetCensus.Binding38.geometry279.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry279.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry279.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding38.geometry279.circles=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry279.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry279.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding38.row279_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row279 Erdos132.IntegralProjection.Page12.model279 Erdos132.IntegralProjection.Page12.old279 Erdos132.IntegralAnchor.Page38.row279 Erdos132.NineQuartetCensus.Binding38.geometry279
    ⟨1,2,48⟩ ⟨1,2,48⟩ _ Erdos132.IntegralReference.Page12.row279_consistent (by decide)
    Erdos132.NineProjective.Page19.row279_checked Erdos132.IntegralProjection.Page12.row279_checked
    align Erdos132.NineQuartetCensus.Page38.row279 Erdos132.NineQuartetCensus.Binding38.labels279 geometry counts Erdos132.NineQuartetCensus.Page38.row279_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row279_three

theorem row280_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x80911b924b4305365d2042cb088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row280.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower38.row280_checked
  have info : Erdos132.NineQuartetCensus.Binding38.geometry280.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry280.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry280.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding38.geometry280.circles=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry280.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry280.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding38.row280_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row280 Erdos132.IntegralProjection.Page12.model280 Erdos132.IntegralProjection.Page12.old280 Erdos132.IntegralAnchor.Page38.row280 Erdos132.NineQuartetCensus.Binding38.geometry280
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page12.row280_consistent (by decide)
    Erdos132.NineProjective.Page19.row280_checked Erdos132.IntegralProjection.Page12.row280_checked
    align Erdos132.NineQuartetCensus.Page38.row280 Erdos132.NineQuartetCensus.Binding38.labels280 geometry counts Erdos132.NineQuartetCensus.Page38.row280_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row280_three

theorem row281_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4aa45156950d44ca54a2290b088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row281.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower38.row281_checked
  have info : Erdos132.NineQuartetCensus.Binding38.geometry281.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry281.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry281.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding38.geometry281.circles=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry281.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry281.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding38.row281_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row281 Erdos132.IntegralProjection.Page12.model281 Erdos132.IntegralProjection.Page12.old281 Erdos132.IntegralAnchor.Page38.row281 Erdos132.NineQuartetCensus.Binding38.geometry281
    ⟨1,3,540⟩ ⟨1,3,540⟩ _ Erdos132.IntegralReference.Page12.row281_consistent (by decide)
    Erdos132.NineProjective.Page19.row281_checked Erdos132.IntegralProjection.Page12.row281_checked
    align Erdos132.NineQuartetCensus.Page38.row281 Erdos132.NineQuartetCensus.Binding38.labels281 geometry counts Erdos132.NineQuartetCensus.Page38.row281_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row281_three

theorem row282_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4aa295aa9465464b5485d90b088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row282.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower38.row282_checked
  have info : Erdos132.NineQuartetCensus.Binding38.geometry282.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry282.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry282.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding38.geometry282.circles=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry282.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry282.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding38.row282_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row282 Erdos132.IntegralProjection.Page12.model282 Erdos132.IntegralProjection.Page12.old282 Erdos132.IntegralAnchor.Page38.row282 Erdos132.NineQuartetCensus.Binding38.geometry282
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page12.row282_consistent (by decide)
    Erdos132.NineProjective.Page19.row282_checked Erdos132.IntegralProjection.Page12.row282_checked
    align Erdos132.NineQuartetCensus.Page38.row282 Erdos132.NineQuartetCensus.Binding38.labels282 geometry counts Erdos132.NineQuartetCensus.Page38.row282_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row282_three

theorem row283_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6db4da89c4db6a349b804813088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row283.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower38.row283_checked
  have info : Erdos132.NineQuartetCensus.Binding38.geometry283.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry283.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry283.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding38.geometry283.circles=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry283.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding38.geometry283.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding38.row283_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row283 Erdos132.IntegralProjection.Page12.model283 Erdos132.IntegralProjection.Page12.old283 Erdos132.IntegralAnchor.Page38.row283 Erdos132.NineQuartetCensus.Binding38.geometry283
    ⟨1,2,1080⟩ ⟨1,2,1080⟩ _ Erdos132.IntegralReference.Page12.row283_consistent (by decide)
    Erdos132.NineProjective.Page19.row283_checked Erdos132.IntegralProjection.Page12.row283_checked
    align Erdos132.NineQuartetCensus.Page38.row283 Erdos132.NineQuartetCensus.Binding38.labels283 geometry counts Erdos132.NineQuartetCensus.Page38.row283_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row283_three

end Erdos132.NineQuartetCensus.Physical38
