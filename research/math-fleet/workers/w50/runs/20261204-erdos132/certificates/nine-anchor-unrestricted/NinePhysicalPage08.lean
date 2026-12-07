import NineCoreRealization
import NineLowerPage08
import NineQuartetPage08
import IntegralBindingPage02

namespace Erdos132.NineQuartetCensus.Physical08
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row75_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb68b68aad09342b8987646c2440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row75.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower08.row75_checked
  have info : Erdos132.NineQuartetCensus.Binding08.geometry75.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry75.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry75.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding08.geometry75.circles=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry75.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry75.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding08.row75_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row75 Erdos132.IntegralProjection.Page02.model75 Erdos132.IntegralProjection.Page02.old75 Erdos132.IntegralAnchor.Page08.row75 Erdos132.NineQuartetCensus.Binding08.geometry75
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page02.row75_consistent (by decide)
    Erdos132.NineProjective.Page04.row75_checked Erdos132.IntegralProjection.Page02.row75_checked
    align Erdos132.NineQuartetCensus.Page08.row75 Erdos132.NineQuartetCensus.Binding08.labels75 geometry counts Erdos132.NineQuartetCensus.Page08.row75_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row75_three

theorem row76_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb55aeba9534aad949d2e264a440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row76.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower08.row76_checked
  have info : Erdos132.NineQuartetCensus.Binding08.geometry76.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry76.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry76.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding08.geometry76.circles=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry76.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry76.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding08.row76_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row76 Erdos132.IntegralProjection.Page02.model76 Erdos132.IntegralProjection.Page02.old76 Erdos132.IntegralAnchor.Page08.row76 Erdos132.NineQuartetCensus.Binding08.geometry76
    ⟨1,2,4410⟩ ⟨1,2,4410⟩ _ Erdos132.IntegralReference.Page02.row76_consistent (by decide)
    Erdos132.NineProjective.Page04.row76_checked Erdos132.IntegralProjection.Page02.row76_checked
    align Erdos132.NineQuartetCensus.Page08.row76 Erdos132.NineQuartetCensus.Binding08.labels76 geometry counts Erdos132.NineQuartetCensus.Page08.row76_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row76_three

theorem row77_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9248d989c32c2d9453b034ca440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row77.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower08.row77_checked
  have info : Erdos132.NineQuartetCensus.Binding08.geometry77.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry77.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry77.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding08.geometry77.circles=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry77.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry77.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding08.row77_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row77 Erdos132.IntegralProjection.Page02.model77 Erdos132.IntegralProjection.Page02.old77 Erdos132.IntegralAnchor.Page08.row77 Erdos132.NineQuartetCensus.Binding08.geometry77
    ⟨1,2,8820⟩ ⟨1,2,8820⟩ _ Erdos132.IntegralReference.Page02.row77_consistent (by decide)
    Erdos132.NineProjective.Page04.row77_checked Erdos132.IntegralProjection.Page02.row77_checked
    align Erdos132.NineQuartetCensus.Page08.row77 Erdos132.NineQuartetCensus.Binding08.labels77 geometry counts Erdos132.NineQuartetCensus.Page08.row77_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row77_three

theorem row78_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92430c69c2a14e510b2d34ca440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row78.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower08.row78_checked
  have info : Erdos132.NineQuartetCensus.Binding08.geometry78.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry78.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry78.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding08.geometry78.circles=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry78.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry78.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding08.row78_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row78 Erdos132.IntegralProjection.Page02.model78 Erdos132.IntegralProjection.Page02.old78 Erdos132.IntegralAnchor.Page08.row78 Erdos132.NineQuartetCensus.Binding08.geometry78
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page02.row78_consistent (by decide)
    Erdos132.NineProjective.Page04.row78_checked Erdos132.IntegralProjection.Page02.row78_checked
    align Erdos132.NineQuartetCensus.Page08.row78 Erdos132.NineQuartetCensus.Binding08.labels78 geometry counts Erdos132.NineQuartetCensus.Page08.row78_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row78_three

theorem row81_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8648a4491b2d50db54a4285a440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page04.row81.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower08.row81_checked
  have info : Erdos132.NineQuartetCensus.Binding08.geometry81.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry81.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry81.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding08.geometry81.circles=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry81.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding08.geometry81.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding08.row81_checked
  exact realized_nine_core Erdos132.NineProjective.Page04.row81 Erdos132.IntegralProjection.Page02.model81 Erdos132.IntegralProjection.Page02.old81 Erdos132.IntegralAnchor.Page08.row81 Erdos132.NineQuartetCensus.Binding08.geometry81
    ⟨1,2,8820⟩ ⟨1,2,8820⟩ _ Erdos132.IntegralReference.Page02.row81_consistent (by decide)
    Erdos132.NineProjective.Page04.row81_checked Erdos132.IntegralProjection.Page02.row81_checked
    align Erdos132.NineQuartetCensus.Page08.row81 Erdos132.NineQuartetCensus.Binding08.labels81 geometry counts Erdos132.NineQuartetCensus.Page08.row81_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row81_three

end Erdos132.NineQuartetCensus.Physical08
