import NineCoreRealization
import NineLowerPage45
import NineQuartetPage45
import IntegralBindingPage15

namespace Erdos132.NineQuartetCensus.Physical45
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row322_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x44d69d4986686e92e02ca8c3288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row322.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower45.row322_checked
  have info : Erdos132.NineQuartetCensus.Binding45.geometry322.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry322.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry322.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding45.geometry322.circles=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry322.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry322.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding45.row322_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row322 Erdos132.IntegralProjection.Page15.model322 Erdos132.IntegralProjection.Page15.old322 Erdos132.IntegralAnchor.Page45.row322 Erdos132.NineQuartetCensus.Binding45.geometry322
    ⟨1,4,270⟩ ⟨1,4,270⟩ _ Erdos132.IntegralReference.Page15.row322_consistent (by decide)
    Erdos132.NineProjective.Page22.row322_checked Erdos132.IntegralProjection.Page15.row322_checked
    align Erdos132.NineQuartetCensus.Page45.row322 Erdos132.NineQuartetCensus.Binding45.labels322 geometry counts Erdos132.NineQuartetCensus.Page45.row322_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row322_three

theorem row323_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d428545b227282a0122903288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row323.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower45.row323_checked
  have info : Erdos132.NineQuartetCensus.Binding45.geometry323.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry323.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry323.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding45.geometry323.circles=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry323.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry323.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding45.row323_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row323 Erdos132.IntegralProjection.Page15.model323 Erdos132.IntegralProjection.Page15.old323 Erdos132.IntegralAnchor.Page45.row323 Erdos132.NineQuartetCensus.Binding45.geometry323
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page15.row323_consistent (by decide)
    Erdos132.NineProjective.Page22.row323_checked Erdos132.IntegralProjection.Page15.row323_checked
    align Erdos132.NineQuartetCensus.Page45.row323 Erdos132.NineQuartetCensus.Binding45.labels323 geometry counts Erdos132.NineQuartetCensus.Page45.row323_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row323_three

theorem row325_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xd260900091804bae38a22cb288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row325.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower45.row325_checked
  have info : Erdos132.NineQuartetCensus.Binding45.geometry325.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry325.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry325.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding45.geometry325.circles=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry325.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry325.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding45.row325_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row325 Erdos132.IntegralProjection.Page15.model325 Erdos132.IntegralProjection.Page15.old325 Erdos132.IntegralAnchor.Page45.row325 Erdos132.NineQuartetCensus.Binding45.geometry325
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page15.row325_consistent (by decide)
    Erdos132.NineProjective.Page22.row325_checked Erdos132.IntegralProjection.Page15.row325_checked
    align Erdos132.NineQuartetCensus.Page45.row325 Erdos132.NineQuartetCensus.Binding45.labels325 geometry counts Erdos132.NineQuartetCensus.Page45.row325_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row325_three

theorem row326_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d965a9586d52964c49b50b288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row326.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower45.row326_checked
  have info : Erdos132.NineQuartetCensus.Binding45.geometry326.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry326.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry326.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding45.geometry326.circles=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry326.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry326.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding45.row326_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row326 Erdos132.IntegralProjection.Page15.model326 Erdos132.IntegralProjection.Page15.old326 Erdos132.IntegralAnchor.Page45.row326 Erdos132.NineQuartetCensus.Binding45.geometry326
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page15.row326_consistent (by decide)
    Erdos132.NineProjective.Page22.row326_checked Erdos132.IntegralProjection.Page15.row326_checked
    align Erdos132.NineQuartetCensus.Page45.row326 Erdos132.NineQuartetCensus.Binding45.labels326 geometry counts Erdos132.NineQuartetCensus.Page45.row326_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row326_three

theorem row327_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1b10108842940b6ab908653288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row327.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower45.row327_checked
  have info : Erdos132.NineQuartetCensus.Binding45.geometry327.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry327.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry327.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding45.geometry327.circles=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry327.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding45.geometry327.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding45.row327_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row327 Erdos132.IntegralProjection.Page15.model327 Erdos132.IntegralProjection.Page15.old327 Erdos132.IntegralAnchor.Page45.row327 Erdos132.NineQuartetCensus.Binding45.geometry327
    ⟨1,2,3780⟩ ⟨1,2,3780⟩ _ Erdos132.IntegralReference.Page15.row327_consistent (by decide)
    Erdos132.NineProjective.Page22.row327_checked Erdos132.IntegralProjection.Page15.row327_checked
    align Erdos132.NineQuartetCensus.Page45.row327 Erdos132.NineQuartetCensus.Binding45.labels327 geometry counts Erdos132.NineQuartetCensus.Page45.row327_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row327_three

end Erdos132.NineQuartetCensus.Physical45
