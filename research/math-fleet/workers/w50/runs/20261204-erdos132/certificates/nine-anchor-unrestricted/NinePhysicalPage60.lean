import NineCoreRealization
import NineLowerPage60
import NineQuartetPage60
import IntegralBindingPage20

namespace Erdos132.NineQuartetCensus.Physical60
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row417_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db71c69476469db5415d560688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row417.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower60.row417_checked
  have info : Erdos132.NineQuartetCensus.Binding60.geometry417.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry417.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry417.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding60.geometry417.circles=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry417.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry417.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding60.row417_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row417 Erdos132.IntegralProjection.Page20.model417 Erdos132.IntegralProjection.Page20.old417 Erdos132.IntegralAnchor.Page60.row417 Erdos132.NineQuartetCensus.Binding60.geometry417
    ⟨1,2,4860⟩ ⟨1,2,4860⟩ _ Erdos132.IntegralReference.Page20.row417_consistent (by decide)
    Erdos132.NineProjective.Page30.row417_checked Erdos132.IntegralProjection.Page20.row417_checked
    align Erdos132.NineQuartetCensus.Page60.row417 Erdos132.NineQuartetCensus.Binding60.labels417 geometry counts Erdos132.NineQuartetCensus.Page60.row417_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row417_three

theorem row419_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49251456256a95475c09b760688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row419.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower60.row419_checked
  have info : Erdos132.NineQuartetCensus.Binding60.geometry419.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry419.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry419.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding60.geometry419.circles=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry419.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry419.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding60.row419_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row419 Erdos132.IntegralProjection.Page20.model419 Erdos132.IntegralProjection.Page20.old419 Erdos132.IntegralAnchor.Page60.row419 Erdos132.NineQuartetCensus.Binding60.geometry419
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page20.row419_consistent (by decide)
    Erdos132.NineProjective.Page30.row419_checked Erdos132.IntegralProjection.Page20.row419_checked
    align Erdos132.NineQuartetCensus.Page60.row419 Erdos132.NineQuartetCensus.Binding60.labels419 geometry counts Erdos132.NineQuartetCensus.Page60.row419_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row419_three

theorem row421_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa90348b51b65a921686cc441688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row421.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower60.row421_checked
  have info : Erdos132.NineQuartetCensus.Binding60.geometry421.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry421.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry421.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding60.geometry421.circles=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry421.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry421.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding60.row421_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row421 Erdos132.IntegralProjection.Page20.model421 Erdos132.IntegralProjection.Page20.old421 Erdos132.IntegralAnchor.Page60.row421 Erdos132.NineQuartetCensus.Binding60.geometry421
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page20.row421_consistent (by decide)
    Erdos132.NineProjective.Page30.row421_checked Erdos132.IntegralProjection.Page20.row421_checked
    align Erdos132.NineQuartetCensus.Page60.row421 Erdos132.NineQuartetCensus.Binding60.labels421 geometry counts Erdos132.NineQuartetCensus.Page60.row421_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row421_three

theorem row422_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dd71d92b74bacd86064a841688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row422.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower60.row422_checked
  have info : Erdos132.NineQuartetCensus.Binding60.geometry422.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry422.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry422.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding60.geometry422.circles=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry422.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry422.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding60.row422_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row422 Erdos132.IntegralProjection.Page20.model422 Erdos132.IntegralProjection.Page20.old422 Erdos132.IntegralAnchor.Page60.row422 Erdos132.NineQuartetCensus.Binding60.geometry422
    ⟨1,2,4860⟩ ⟨1,2,4860⟩ _ Erdos132.IntegralReference.Page20.row422_consistent (by decide)
    Erdos132.NineProjective.Page30.row422_checked Erdos132.IntegralProjection.Page20.row422_checked
    align Erdos132.NineQuartetCensus.Page60.row422 Erdos132.NineQuartetCensus.Binding60.labels422 geometry counts Erdos132.NineQuartetCensus.Page60.row422_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row422_three

theorem row423_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6db08351365b4d90d064a4c1688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row423.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower60.row423_checked
  have info : Erdos132.NineQuartetCensus.Binding60.geometry423.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry423.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry423.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding60.geometry423.circles=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry423.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding60.geometry423.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding60.row423_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row423 Erdos132.IntegralProjection.Page20.model423 Erdos132.IntegralProjection.Page20.old423 Erdos132.IntegralAnchor.Page60.row423 Erdos132.NineQuartetCensus.Binding60.geometry423
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page20.row423_consistent (by decide)
    Erdos132.NineProjective.Page30.row423_checked Erdos132.IntegralProjection.Page20.row423_checked
    align Erdos132.NineQuartetCensus.Page60.row423 Erdos132.NineQuartetCensus.Binding60.labels423 geometry counts Erdos132.NineQuartetCensus.Page60.row423_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row423_three

end Erdos132.NineQuartetCensus.Physical60
