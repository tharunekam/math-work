import NineCoreRealization
import NineLowerPage69
import NineQuartetPage69
import IntegralBindingPage23

namespace Erdos132.NineQuartetCensus.Physical69
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row480_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x914915924a9cb154cab03b1a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row480.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower69.row480_checked
  have info : Erdos132.NineQuartetCensus.Binding69.geometry480.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry480.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry480.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding69.geometry480.circles=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry480.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry480.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding69.row480_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row480 Erdos132.IntegralProjection.Page23.model480 Erdos132.IntegralProjection.Page23.old480 Erdos132.IntegralAnchor.Page69.row480 Erdos132.NineQuartetCensus.Binding69.geometry480
    ⟨1,2,17010⟩ ⟨1,2,17010⟩ _ Erdos132.IntegralReference.Page23.row480_consistent (by decide)
    Erdos132.NineProjective.Page34.row480_checked Erdos132.IntegralProjection.Page23.row480_checked
    align Erdos132.NineQuartetCensus.Page69.row480 Erdos132.NineQuartetCensus.Binding69.labels480 geometry counts Erdos132.NineQuartetCensus.Page69.row480_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row480_three

theorem row481_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb68b50b6d0a5424102a21822688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row481.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower69.row481_checked
  have info : Erdos132.NineQuartetCensus.Binding69.geometry481.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry481.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry481.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding69.geometry481.circles=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry481.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry481.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding69.row481_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row481 Erdos132.IntegralProjection.Page23.model481 Erdos132.IntegralProjection.Page23.old481 Erdos132.IntegralAnchor.Page69.row481 Erdos132.NineQuartetCensus.Binding69.geometry481
    ⟨1,2,4410⟩ ⟨1,2,4410⟩ _ Erdos132.IntegralReference.Page23.row481_consistent (by decide)
    Erdos132.NineProjective.Page34.row481_checked Erdos132.IntegralProjection.Page23.row481_checked
    align Erdos132.NineQuartetCensus.Page69.row481 Erdos132.NineQuartetCensus.Binding69.labels481 geometry counts Erdos132.NineQuartetCensus.Page69.row481_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row481_three

theorem row482_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x26920da442a520494190d822688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row482.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower69.row482_checked
  have info : Erdos132.NineQuartetCensus.Binding69.geometry482.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry482.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry482.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding69.geometry482.circles=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry482.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry482.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding69.row482_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row482 Erdos132.IntegralProjection.Page23.model482 Erdos132.IntegralProjection.Page23.old482 Erdos132.IntegralAnchor.Page69.row482 Erdos132.NineQuartetCensus.Binding69.geometry482
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page23.row482_consistent (by decide)
    Erdos132.NineProjective.Page34.row482_checked Erdos132.IntegralProjection.Page23.row482_checked
    align Erdos132.NineQuartetCensus.Page69.row482 Erdos132.NineQuartetCensus.Binding69.labels482 geometry counts Erdos132.NineQuartetCensus.Page69.row482_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row482_three

theorem row484_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4536d26ba85ac276068aa22688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row484.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower69.row484_checked
  have info : Erdos132.NineQuartetCensus.Binding69.geometry484.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry484.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry484.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding69.geometry484.circles=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry484.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry484.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding69.row484_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row484 Erdos132.IntegralProjection.Page23.model484 Erdos132.IntegralProjection.Page23.old484 Erdos132.IntegralAnchor.Page69.row484 Erdos132.NineQuartetCensus.Binding69.geometry484
    ⟨1,2,12⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page23.row484_consistent (by decide)
    Erdos132.NineProjective.Page34.row484_checked Erdos132.IntegralProjection.Page23.row484_checked
    align Erdos132.NineQuartetCensus.Page69.row484 Erdos132.NineQuartetCensus.Binding69.labels484 geometry counts Erdos132.NineQuartetCensus.Page69.row484_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row484_three

theorem row486_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49289296548a96231529da62688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row486.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower69.row486_checked
  have info : Erdos132.NineQuartetCensus.Binding69.geometry486.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry486.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry486.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding69.geometry486.circles=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry486.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding69.geometry486.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding69.row486_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row486 Erdos132.IntegralProjection.Page23.model486 Erdos132.IntegralProjection.Page23.old486 Erdos132.IntegralAnchor.Page69.row486 Erdos132.NineQuartetCensus.Binding69.geometry486
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page23.row486_consistent (by decide)
    Erdos132.NineProjective.Page34.row486_checked Erdos132.IntegralProjection.Page23.row486_checked
    align Erdos132.NineQuartetCensus.Page69.row486 Erdos132.NineQuartetCensus.Binding69.labels486 geometry counts Erdos132.NineQuartetCensus.Page69.row486_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row486_three

end Erdos132.NineQuartetCensus.Physical69
