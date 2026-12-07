import NineCoreRealization
import NineLowerPage71
import NineQuartetPage71
import IntegralBindingPage23

namespace Erdos132.NineQuartetCensus.Physical71
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row493_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db6aa0eb4ab4ec01511c162688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row493.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower71.row493_checked
  have info : Erdos132.NineQuartetCensus.Binding71.geometry493.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry493.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry493.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding71.geometry493.circles=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry493.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry493.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding71.row493_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row493 Erdos132.IntegralProjection.Page23.model493 Erdos132.IntegralProjection.Page23.old493 Erdos132.IntegralAnchor.Page71.row493 Erdos132.NineQuartetCensus.Binding71.geometry493
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page23.row493_consistent (by decide)
    Erdos132.NineProjective.Page35.row493_checked Erdos132.IntegralProjection.Page23.row493_checked
    align Erdos132.NineQuartetCensus.Page71.row493 Erdos132.NineQuartetCensus.Binding71.labels493 geometry counts Erdos132.NineQuartetCensus.Page71.row493_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row493_three

theorem row494_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x925865261aa196266a951362688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row494.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower71.row494_checked
  have info : Erdos132.NineQuartetCensus.Binding71.geometry494.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry494.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry494.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding71.geometry494.circles=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry494.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry494.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding71.row494_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row494 Erdos132.IntegralProjection.Page23.model494 Erdos132.IntegralProjection.Page23.old494 Erdos132.IntegralAnchor.Page71.row494 Erdos132.NineQuartetCensus.Binding71.geometry494
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page23.row494_consistent (by decide)
    Erdos132.NineProjective.Page35.row494_checked Erdos132.IntegralProjection.Page23.row494_checked
    align Erdos132.NineQuartetCensus.Page71.row494 Erdos132.NineQuartetCensus.Binding71.labels494 geometry counts Erdos132.NineQuartetCensus.Page71.row494_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row494_three

theorem row495_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d96996148989aa53529362688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row495.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower71.row495_checked
  have info : Erdos132.NineQuartetCensus.Binding71.geometry495.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry495.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry495.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding71.geometry495.circles=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry495.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry495.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding71.row495_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row495 Erdos132.IntegralProjection.Page23.model495 Erdos132.IntegralProjection.Page23.old495 Erdos132.IntegralAnchor.Page71.row495 Erdos132.NineQuartetCensus.Binding71.geometry495
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page23.row495_consistent (by decide)
    Erdos132.NineProjective.Page35.row495_checked Erdos132.IntegralProjection.Page23.row495_checked
    align Erdos132.NineQuartetCensus.Page71.row495 Erdos132.NineQuartetCensus.Binding71.labels495 geometry counts Erdos132.NineQuartetCensus.Page71.row495_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row495_three

theorem row496_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x459a69b6968a51bb5b6a9762688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row496.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower71.row496_checked
  have info : Erdos132.NineQuartetCensus.Binding71.geometry496.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry496.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry496.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding71.geometry496.circles=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry496.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry496.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding71.row496_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row496 Erdos132.IntegralProjection.Page23.model496 Erdos132.IntegralProjection.Page23.old496 Erdos132.IntegralAnchor.Page71.row496 Erdos132.NineQuartetCensus.Binding71.geometry496
    ⟨1,2,630⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page23.row496_consistent (by decide)
    Erdos132.NineProjective.Page35.row496_checked Erdos132.IntegralProjection.Page23.row496_checked
    align Erdos132.NineQuartetCensus.Page71.row496 Erdos132.NineQuartetCensus.Binding71.labels496 geometry counts Erdos132.NineQuartetCensus.Page71.row496_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row496_three

theorem row498_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x48a555469201568542868803688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page35.row498.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower71.row498_checked
  have info : Erdos132.NineQuartetCensus.Binding71.geometry498.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry498.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry498.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding71.geometry498.circles=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry498.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding71.geometry498.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding71.row498_checked
  exact realized_nine_core Erdos132.NineProjective.Page35.row498 Erdos132.IntegralProjection.Page23.model498 Erdos132.IntegralProjection.Page23.old498 Erdos132.IntegralAnchor.Page71.row498 Erdos132.NineQuartetCensus.Binding71.geometry498
    ⟨1,2,3150⟩ ⟨1,2,3150⟩ _ Erdos132.IntegralReference.Page23.row498_consistent (by decide)
    Erdos132.NineProjective.Page35.row498_checked Erdos132.IntegralProjection.Page23.row498_checked
    align Erdos132.NineQuartetCensus.Page71.row498 Erdos132.NineQuartetCensus.Binding71.labels498 geometry counts Erdos132.NineQuartetCensus.Page71.row498_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row498_three

end Erdos132.NineQuartetCensus.Physical71
