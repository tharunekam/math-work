import NineCoreRealization
import NineLowerPage44
import NineQuartetPage44
import IntegralBindingPage14

namespace Erdos132.NineQuartetCensus.Physical44
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row314_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da95a284a2162014b2111a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row314.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower44.row314_checked
  have info : Erdos132.NineQuartetCensus.Binding44.geometry314.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry314.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry314.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding44.geometry314.circles=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry314.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry314.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding44.row314_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row314 Erdos132.IntegralProjection.Page14.model314 Erdos132.IntegralProjection.Page14.old314 Erdos132.IntegralAnchor.Page44.row314 Erdos132.NineQuartetCensus.Binding44.geometry314
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page14.row314_consistent (by decide)
    Erdos132.NineProjective.Page22.row314_checked Erdos132.IntegralProjection.Page14.row314_checked
    align Erdos132.NineQuartetCensus.Page44.row314 Erdos132.NineQuartetCensus.Binding44.labels314 geometry counts Erdos132.NineQuartetCensus.Page44.row314_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row314_three

theorem row315_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da95b254ad52935590a31a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row315.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower44.row315_checked
  have info : Erdos132.NineQuartetCensus.Binding44.geometry315.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry315.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry315.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding44.geometry315.circles=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry315.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry315.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding44.row315_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row315 Erdos132.IntegralProjection.Page14.model315 Erdos132.IntegralProjection.Page14.old315 Erdos132.IntegralAnchor.Page44.row315 Erdos132.NineQuartetCensus.Binding44.geometry315
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page14.row315_consistent (by decide)
    Erdos132.NineProjective.Page22.row315_checked Erdos132.IntegralProjection.Page14.row315_checked
    align Erdos132.NineQuartetCensus.Page44.row315 Erdos132.NineQuartetCensus.Binding44.labels315 geometry counts Erdos132.NineQuartetCensus.Page44.row315_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row315_three

theorem row316_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1142240002a00a1a8b29c51a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row316.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower44.row316_checked
  have info : Erdos132.NineQuartetCensus.Binding44.geometry316.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry316.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry316.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding44.geometry316.circles=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry316.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry316.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding44.row316_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row316 Erdos132.IntegralProjection.Page14.model316 Erdos132.IntegralProjection.Page14.old316 Erdos132.IntegralAnchor.Page44.row316 Erdos132.NineQuartetCensus.Binding44.geometry316
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page14.row316_consistent (by decide)
    Erdos132.NineProjective.Page22.row316_checked Erdos132.IntegralProjection.Page14.row316_checked
    align Erdos132.NineQuartetCensus.Page44.row316 Erdos132.NineQuartetCensus.Binding44.labels316 geometry counts Erdos132.NineQuartetCensus.Page44.row316_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row316_three

theorem row317_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d06914d080291b1368d51a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row317.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower44.row317_checked
  have info : Erdos132.NineQuartetCensus.Binding44.geometry317.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry317.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry317.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding44.geometry317.circles=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry317.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry317.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding44.row317_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row317 Erdos132.IntegralProjection.Page14.model317 Erdos132.IntegralProjection.Page14.old317 Erdos132.IntegralAnchor.Page44.row317 Erdos132.NineQuartetCensus.Binding44.geometry317
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page14.row317_consistent (by decide)
    Erdos132.NineProjective.Page22.row317_checked Erdos132.IntegralProjection.Page14.row317_checked
    align Erdos132.NineQuartetCensus.Page44.row317 Erdos132.NineQuartetCensus.Binding44.labels317 geometry counts Erdos132.NineQuartetCensus.Page44.row317_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row317_three

theorem row318_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xaecb6c4eb2aa96911a95a71a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page22.row318.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower44.row318_checked
  have info : Erdos132.NineQuartetCensus.Binding44.geometry318.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry318.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry318.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding44.geometry318.circles=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry318.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding44.geometry318.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding44.row318_checked
  exact realized_nine_core Erdos132.NineProjective.Page22.row318 Erdos132.IntegralProjection.Page14.model318 Erdos132.IntegralProjection.Page14.old318 Erdos132.IntegralAnchor.Page44.row318 Erdos132.NineQuartetCensus.Binding44.geometry318
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page14.row318_consistent (by decide)
    Erdos132.NineProjective.Page22.row318_checked Erdos132.IntegralProjection.Page14.row318_checked
    align Erdos132.NineQuartetCensus.Page44.row318 Erdos132.NineQuartetCensus.Binding44.labels318 geometry counts Erdos132.NineQuartetCensus.Page44.row318_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row318_three

end Erdos132.NineQuartetCensus.Physical44
