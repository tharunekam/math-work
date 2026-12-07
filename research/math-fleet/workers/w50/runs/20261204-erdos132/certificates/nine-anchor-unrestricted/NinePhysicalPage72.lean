import NineCoreRealization
import NineLowerPage72
import NineQuartetPage72
import IntegralBindingPage24

namespace Erdos132.NineQuartetCensus.Physical72
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row500_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2cae3a2bb200e0a8b803688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row500.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower72.row500_checked
  have info : Erdos132.NineQuartetCensus.Binding72.geometry500.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry500.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry500.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding72.geometry500.circles=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry500.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry500.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding72.row500_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row500 Erdos132.IntegralProjection.Page24.model500 Erdos132.IntegralProjection.Page24.old500 Erdos132.IntegralAnchor.Page72.row500 Erdos132.NineQuartetCensus.Binding72.geometry500
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page24.row500_consistent (by decide)
    Erdos132.NineProjective.Page36.row500_checked Erdos132.IntegralProjection.Page24.row500_checked
    align Erdos132.NineQuartetCensus.Page72.row500 Erdos132.NineQuartetCensus.Binding72.labels500 geometry counts Erdos132.NineQuartetCensus.Page72.row500_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row500_three

theorem row502_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d85686d8b43762b5075a503688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row502.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower72.row502_checked
  have info : Erdos132.NineQuartetCensus.Binding72.geometry502.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry502.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry502.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding72.geometry502.circles=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry502.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry502.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding72.row502_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row502 Erdos132.IntegralProjection.Page24.model502 Erdos132.IntegralProjection.Page24.old502 Erdos132.IntegralAnchor.Page72.row502 Erdos132.NineQuartetCensus.Binding72.geometry502
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page24.row502_consistent (by decide)
    Erdos132.NineProjective.Page36.row502_checked Erdos132.IntegralProjection.Page24.row502_checked
    align Erdos132.NineQuartetCensus.Page72.row502 Erdos132.NineQuartetCensus.Binding72.labels502 geometry counts Erdos132.NineQuartetCensus.Page72.row502_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row502_three

theorem row504_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9360d00386065a0c428a60b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row504.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower72.row504_checked
  have info : Erdos132.NineQuartetCensus.Binding72.geometry504.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry504.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry504.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding72.geometry504.circles=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry504.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry504.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding72.row504_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row504 Erdos132.IntegralProjection.Page24.model504 Erdos132.IntegralProjection.Page24.old504 Erdos132.IntegralAnchor.Page72.row504 Erdos132.NineQuartetCensus.Binding72.geometry504
    ⟨1,2,78936⟩ ⟨1,2,78936⟩ _ Erdos132.IntegralReference.Page24.row504_consistent (by decide)
    Erdos132.NineProjective.Page36.row504_checked Erdos132.IntegralProjection.Page24.row504_checked
    align Erdos132.NineQuartetCensus.Page72.row504 Erdos132.NineQuartetCensus.Binding72.labels504 geometry counts Erdos132.NineQuartetCensus.Page72.row504_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row504_three

theorem row505_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x49a4928da3138910a26cc88b688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row505.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower72.row505_checked
  have info : Erdos132.NineQuartetCensus.Binding72.geometry505.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry505.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry505.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding72.geometry505.circles=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry505.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry505.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding72.row505_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row505 Erdos132.IntegralProjection.Page24.model505 Erdos132.IntegralProjection.Page24.old505 Erdos132.IntegralAnchor.Page72.row505 Erdos132.NineQuartetCensus.Binding72.geometry505
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page24.row505_consistent (by decide)
    Erdos132.NineProjective.Page36.row505_checked Erdos132.IntegralProjection.Page24.row505_checked
    align Erdos132.NineQuartetCensus.Page72.row505 Erdos132.NineQuartetCensus.Binding72.labels505 geometry counts Erdos132.NineQuartetCensus.Page72.row505_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row505_three

theorem row506_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49250c4cb94ba444ccaab8cb688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page36.row506.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower72.row506_checked
  have info : Erdos132.NineQuartetCensus.Binding72.geometry506.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry506.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry506.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding72.geometry506.circles=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry506.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding72.geometry506.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding72.row506_checked
  exact realized_nine_core Erdos132.NineProjective.Page36.row506 Erdos132.IntegralProjection.Page24.model506 Erdos132.IntegralProjection.Page24.old506 Erdos132.IntegralAnchor.Page72.row506 Erdos132.NineQuartetCensus.Binding72.geometry506
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page24.row506_consistent (by decide)
    Erdos132.NineProjective.Page36.row506_checked Erdos132.IntegralProjection.Page24.row506_checked
    align Erdos132.NineQuartetCensus.Page72.row506 Erdos132.NineQuartetCensus.Binding72.labels506 geometry counts Erdos132.NineQuartetCensus.Page72.row506_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row506_three

end Erdos132.NineQuartetCensus.Physical72
