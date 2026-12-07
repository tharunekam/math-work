import NineCoreRealization
import NineLowerPage39
import NineQuartetPage39
import IntegralBindingPage13

namespace Erdos132.NineQuartetCensus.Physical39
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row284_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4174d7080482d349c412653088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row284.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower39.row284_checked
  have info : Erdos132.NineQuartetCensus.Binding39.geometry284.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry284.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry284.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding39.geometry284.circles=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry284.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry284.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding39.row284_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row284 Erdos132.IntegralProjection.Page13.model284 Erdos132.IntegralProjection.Page13.old284 Erdos132.IntegralAnchor.Page39.row284 Erdos132.NineQuartetCensus.Binding39.geometry284
    ⟨1,2,2520⟩ ⟨1,2,5040⟩ _ Erdos132.IntegralReference.Page13.row284_consistent (by decide)
    Erdos132.NineProjective.Page19.row284_checked Erdos132.IntegralProjection.Page13.row284_checked
    align Erdos132.NineQuartetCensus.Page39.row284 Erdos132.NineQuartetCensus.Binding39.labels284 geometry counts Erdos132.NineQuartetCensus.Page39.row284_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row284_three

theorem row287_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d44b74b54a3586a9802713088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row287.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower39.row287_checked
  have info : Erdos132.NineQuartetCensus.Binding39.geometry287.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry287.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry287.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding39.geometry287.circles=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry287.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry287.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding39.row287_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row287 Erdos132.IntegralProjection.Page13.model287 Erdos132.IntegralProjection.Page13.old287 Erdos132.IntegralAnchor.Page39.row287 Erdos132.NineQuartetCensus.Binding39.geometry287
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page13.row287_consistent (by decide)
    Erdos132.NineProjective.Page19.row287_checked Erdos132.IntegralProjection.Page13.row287_checked
    align Erdos132.NineQuartetCensus.Page39.row287 Erdos132.NineQuartetCensus.Binding39.labels287 geometry counts Erdos132.NineQuartetCensus.Page39.row287_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row287_three

theorem row289_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9123218642d14a36d982c31b088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row289.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower39.row289_checked
  have info : Erdos132.NineQuartetCensus.Binding39.geometry289.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry289.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry289.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding39.geometry289.circles=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry289.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry289.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding39.row289_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row289 Erdos132.IntegralProjection.Page13.model289 Erdos132.IntegralProjection.Page13.old289 Erdos132.IntegralAnchor.Page39.row289 Erdos132.NineQuartetCensus.Binding39.geometry289
    ⟨1,3,180⟩ ⟨1,3,180⟩ _ Erdos132.IntegralReference.Page13.row289_consistent (by decide)
    Erdos132.NineProjective.Page19.row289_checked Erdos132.IntegralProjection.Page13.row289_checked
    align Erdos132.NineQuartetCensus.Page39.row289 Erdos132.NineQuartetCensus.Binding39.labels289 geometry counts Erdos132.NineQuartetCensus.Page39.row289_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row289_three

theorem row290_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4934935046824e4b030ada23088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row290.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower39.row290_checked
  have info : Erdos132.NineQuartetCensus.Binding39.geometry290.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry290.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry290.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding39.geometry290.circles=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry290.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry290.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding39.row290_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row290 Erdos132.IntegralProjection.Page13.model290 Erdos132.IntegralProjection.Page13.old290 Erdos132.IntegralAnchor.Page39.row290 Erdos132.NineQuartetCensus.Binding39.geometry290
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page13.row290_consistent (by decide)
    Erdos132.NineProjective.Page19.row290_checked Erdos132.IntegralProjection.Page13.row290_checked
    align Erdos132.NineQuartetCensus.Page39.row290 Erdos132.NineQuartetCensus.Binding39.labels290 geometry counts Erdos132.NineQuartetCensus.Page39.row290_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row290_three

theorem row291_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2ca6c364345129a0b063088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page19.row291.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower39.row291_checked
  have info : Erdos132.NineQuartetCensus.Binding39.geometry291.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry291.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry291.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding39.geometry291.circles=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry291.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding39.geometry291.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding39.row291_checked
  exact realized_nine_core Erdos132.NineProjective.Page19.row291 Erdos132.IntegralProjection.Page13.model291 Erdos132.IntegralProjection.Page13.old291 Erdos132.IntegralAnchor.Page39.row291 Erdos132.NineQuartetCensus.Binding39.geometry291
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page13.row291_consistent (by decide)
    Erdos132.NineProjective.Page19.row291_checked Erdos132.IntegralProjection.Page13.row291_checked
    align Erdos132.NineQuartetCensus.Page39.row291 Erdos132.NineQuartetCensus.Binding39.labels291 geometry counts Erdos132.NineQuartetCensus.Page39.row291_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row291_three

end Erdos132.NineQuartetCensus.Physical39
