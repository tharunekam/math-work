import NineCoreRealization
import NineLowerPage47
import NineQuartetPage47
import IntegralBindingPage15

namespace Erdos132.NineQuartetCensus.Physical47
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row334_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6daeb16ba1bb41101293223288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row334.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower47.row334_checked
  have info : Erdos132.NineQuartetCensus.Binding47.geometry334.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry334.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry334.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding47.geometry334.circles=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry334.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry334.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding47.row334_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row334 Erdos132.IntegralProjection.Page15.model334 Erdos132.IntegralProjection.Page15.old334 Erdos132.IntegralAnchor.Page47.row334 Erdos132.NineQuartetCensus.Binding47.geometry334
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page15.row334_consistent (by decide)
    Erdos132.NineProjective.Page23.row334_checked Erdos132.IntegralProjection.Page15.row334_checked
    align Erdos132.NineQuartetCensus.Page47.row334 Erdos132.NineQuartetCensus.Binding47.labels334 geometry counts Erdos132.NineQuartetCensus.Page47.row334_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row334_three

theorem row335_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xaedb1846c0e974181c963063288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row335.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower47.row335_checked
  have info : Erdos132.NineQuartetCensus.Binding47.geometry335.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry335.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry335.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding47.geometry335.circles=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry335.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry335.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding47.row335_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row335 Erdos132.IntegralProjection.Page15.model335 Erdos132.IntegralProjection.Page15.old335 Erdos132.IntegralAnchor.Page47.row335 Erdos132.NineQuartetCensus.Binding47.geometry335
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page15.row335_consistent (by decide)
    Erdos132.NineProjective.Page23.row335_checked Erdos132.IntegralProjection.Page15.row335_checked
    align Erdos132.NineQuartetCensus.Page47.row335 Erdos132.NineQuartetCensus.Binding47.labels335 geometry counts Erdos132.NineQuartetCensus.Page47.row335_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row335_three

theorem row336_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x10b82301c2e18a11142cd663288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row336.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower47.row336_checked
  have info : Erdos132.NineQuartetCensus.Binding47.geometry336.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry336.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry336.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding47.geometry336.circles=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry336.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry336.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding47.row336_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row336 Erdos132.IntegralProjection.Page15.model336 Erdos132.IntegralProjection.Page15.old336 Erdos132.IntegralAnchor.Page47.row336 Erdos132.NineQuartetCensus.Binding47.geometry336
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page15.row336_consistent (by decide)
    Erdos132.NineProjective.Page23.row336_checked Erdos132.IntegralProjection.Page15.row336_checked
    align Erdos132.NineQuartetCensus.Page47.row336 Erdos132.NineQuartetCensus.Binding47.labels336 geometry counts Erdos132.NineQuartetCensus.Page47.row336_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row336_three

theorem row337_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xc315d0431418c9b64a63288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row337.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower47.row337_checked
  have info : Erdos132.NineQuartetCensus.Binding47.geometry337.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry337.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry337.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding47.geometry337.circles=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry337.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry337.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding47.row337_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row337 Erdos132.IntegralProjection.Page15.model337 Erdos132.IntegralProjection.Page15.old337 Erdos132.IntegralAnchor.Page47.row337 Erdos132.NineQuartetCensus.Binding47.geometry337
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page15.row337_consistent (by decide)
    Erdos132.NineProjective.Page23.row337_checked Erdos132.IntegralProjection.Page15.row337_checked
    align Erdos132.NineQuartetCensus.Page47.row337 Erdos132.NineQuartetCensus.Binding47.labels337 geometry counts Erdos132.NineQuartetCensus.Page47.row337_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row337_three

theorem row338_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x9244205228a48a20222ca0a3288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row338.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower47.row338_checked
  have info : Erdos132.NineQuartetCensus.Binding47.geometry338.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry338.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry338.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding47.geometry338.circles=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry338.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding47.geometry338.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding47.row338_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row338 Erdos132.IntegralProjection.Page15.model338 Erdos132.IntegralProjection.Page15.old338 Erdos132.IntegralAnchor.Page47.row338 Erdos132.NineQuartetCensus.Binding47.geometry338
    ⟨1,2,360⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page15.row338_consistent (by decide)
    Erdos132.NineProjective.Page23.row338_checked Erdos132.IntegralProjection.Page15.row338_checked
    align Erdos132.NineQuartetCensus.Page47.row338 Erdos132.NineQuartetCensus.Binding47.labels338 geometry counts Erdos132.NineQuartetCensus.Page47.row338_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row338_three

end Erdos132.NineQuartetCensus.Physical47
