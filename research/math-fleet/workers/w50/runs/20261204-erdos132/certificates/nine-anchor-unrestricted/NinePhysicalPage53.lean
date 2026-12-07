import NineCoreRealization
import NineLowerPage53
import NineQuartetPage53
import IntegralBindingPage17

namespace Erdos132.NineQuartetCensus.Physical53
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row377_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x26964974965b46d4ca46cb0b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row377.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower53.row377_checked
  have info : Erdos132.NineQuartetCensus.Binding53.geometry377.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry377.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry377.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding53.geometry377.circles=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry377.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry377.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding53.row377_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row377 Erdos132.IntegralProjection.Page17.model377 Erdos132.IntegralProjection.Page17.old377 Erdos132.IntegralAnchor.Page53.row377 Erdos132.NineQuartetCensus.Binding53.geometry377
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page17.row377_consistent (by decide)
    Erdos132.NineProjective.Page26.row377_checked Erdos132.IntegralProjection.Page17.row377_checked
    align Erdos132.NineQuartetCensus.Page53.row377 Erdos132.NineQuartetCensus.Binding53.labels377 geometry counts Erdos132.NineQuartetCensus.Page53.row377_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row377_three

theorem row379_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1081956036151015422c313488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row379.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower53.row379_checked
  have info : Erdos132.NineQuartetCensus.Binding53.geometry379.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry379.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry379.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding53.geometry379.circles=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry379.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry379.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding53.row379_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row379 Erdos132.IntegralProjection.Page17.model379 Erdos132.IntegralProjection.Page17.old379 Erdos132.IntegralAnchor.Page53.row379 Erdos132.NineQuartetCensus.Binding53.geometry379
    ⟨1,2,5040⟩ ⟨1,2,5040⟩ _ Erdos132.IntegralReference.Page17.row379_consistent (by decide)
    Erdos132.NineProjective.Page26.row379_checked Erdos132.IntegralProjection.Page17.row379_checked
    align Erdos132.NineQuartetCensus.Page53.row379 Erdos132.NineQuartetCensus.Binding53.labels379 geometry counts Erdos132.NineQuartetCensus.Page53.row379_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row379_three

theorem row380_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb48ac3b012016134a345221b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row380.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower53.row380_checked
  have info : Erdos132.NineQuartetCensus.Binding53.geometry380.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry380.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry380.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding53.geometry380.circles=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry380.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry380.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding53.row380_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row380 Erdos132.IntegralProjection.Page17.model380 Erdos132.IntegralProjection.Page17.old380 Erdos132.IntegralAnchor.Page53.row380 Erdos132.NineQuartetCensus.Binding53.geometry380
    ⟨1,2,2520⟩ ⟨1,2,5040⟩ _ Erdos132.IntegralReference.Page17.row380_consistent (by decide)
    Erdos132.NineProjective.Page26.row380_checked Erdos132.IntegralProjection.Page17.row380_checked
    align Erdos132.NineQuartetCensus.Page53.row380 Erdos132.NineQuartetCensus.Binding53.labels380 geometry counts Erdos132.NineQuartetCensus.Page53.row380_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row380_three

theorem row381_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9218dc3238952a311945845b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row381.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower53.row381_checked
  have info : Erdos132.NineQuartetCensus.Binding53.geometry381.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry381.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry381.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding53.geometry381.circles=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry381.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry381.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding53.row381_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row381 Erdos132.IntegralProjection.Page17.model381 Erdos132.IntegralProjection.Page17.old381 Erdos132.IntegralAnchor.Page53.row381 Erdos132.NineQuartetCensus.Binding53.geometry381
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page17.row381_consistent (by decide)
    Erdos132.NineProjective.Page26.row381_checked Erdos132.IntegralProjection.Page17.row381_checked
    align Erdos132.NineQuartetCensus.Page53.row381 Erdos132.NineQuartetCensus.Binding53.labels381 geometry counts Erdos132.NineQuartetCensus.Page53.row381_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row381_three

theorem row385_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6d38db8dc7137147194ca85b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row385.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower53.row385_checked
  have info : Erdos132.NineQuartetCensus.Binding53.geometry385.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry385.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry385.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding53.geometry385.circles=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry385.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding53.geometry385.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding53.row385_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row385 Erdos132.IntegralProjection.Page17.model385 Erdos132.IntegralProjection.Page17.old385 Erdos132.IntegralAnchor.Page53.row385 Erdos132.NineQuartetCensus.Binding53.geometry385
    ⟨1,2,216⟩ ⟨1,2,108⟩ _ Erdos132.IntegralReference.Page17.row385_consistent (by decide)
    Erdos132.NineProjective.Page26.row385_checked Erdos132.IntegralProjection.Page17.row385_checked
    align Erdos132.NineQuartetCensus.Page53.row385 Erdos132.NineQuartetCensus.Binding53.labels385 geometry counts Erdos132.NineQuartetCensus.Page53.row385_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row385_three

end Erdos132.NineQuartetCensus.Physical53
