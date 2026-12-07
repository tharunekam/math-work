import NineCoreRealization
import NineLowerPage76
import NineQuartetPage76
import IntegralBindingPage25

namespace Erdos132.NineQuartetCensus.Physical76
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row526_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa20d40c2103a224e34e3688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row526.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower76.row526_checked
  have info : Erdos132.NineQuartetCensus.Binding76.geometry526.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry526.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry526.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding76.geometry526.circles=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry526.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry526.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding76.row526_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row526 Erdos132.IntegralProjection.Page25.model526 Erdos132.IntegralProjection.Page25.old526 Erdos132.IntegralAnchor.Page76.row526 Erdos132.NineQuartetCensus.Binding76.geometry526
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page25.row526_consistent (by decide)
    Erdos132.NineProjective.Page38.row526_checked Erdos132.IntegralProjection.Page25.row526_checked
    align Erdos132.NineQuartetCensus.Page76.row526 Erdos132.NineQuartetCensus.Binding76.labels526 geometry counts Erdos132.NineQuartetCensus.Page76.row526_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row526_three

theorem row528_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x35d4494ed26b8aa555a99523688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row528.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower76.row528_checked
  have info : Erdos132.NineQuartetCensus.Binding76.geometry528.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry528.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry528.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding76.geometry528.circles=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry528.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry528.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding76.row528_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row528 Erdos132.IntegralProjection.Page25.model528 Erdos132.IntegralProjection.Page25.old528 Erdos132.IntegralAnchor.Page76.row528 Erdos132.NineQuartetCensus.Binding76.geometry528
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page25.row528_consistent (by decide)
    Erdos132.NineProjective.Page38.row528_checked Erdos132.IntegralProjection.Page25.row528_checked
    align Erdos132.NineQuartetCensus.Page76.row528 Erdos132.NineQuartetCensus.Binding76.labels528 geometry counts Erdos132.NineQuartetCensus.Page76.row528_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row528_three

theorem row531_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4a24125105244d061ab21163688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row531.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower76.row531_checked
  have info : Erdos132.NineQuartetCensus.Binding76.geometry531.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry531.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry531.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding76.geometry531.circles=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry531.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry531.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding76.row531_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row531 Erdos132.IntegralProjection.Page25.model531 Erdos132.IntegralProjection.Page25.old531 Erdos132.IntegralAnchor.Page76.row531 Erdos132.NineQuartetCensus.Binding76.geometry531
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page25.row531_consistent (by decide)
    Erdos132.NineProjective.Page38.row531_checked Erdos132.IntegralProjection.Page25.row531_checked
    align Erdos132.NineQuartetCensus.Page76.row531 Erdos132.NineQuartetCensus.Binding76.labels531 geometry counts Erdos132.NineQuartetCensus.Page76.row531_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row531_three

theorem row532_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb5db6d2e9ad96ec865699363688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row532.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower76.row532_checked
  have info : Erdos132.NineQuartetCensus.Binding76.geometry532.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry532.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry532.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding76.geometry532.circles=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry532.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry532.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding76.row532_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row532 Erdos132.IntegralProjection.Page25.model532 Erdos132.IntegralProjection.Page25.old532 Erdos132.IntegralAnchor.Page76.row532 Erdos132.NineQuartetCensus.Binding76.geometry532
    ⟨1,2,60⟩ ⟨1,2,60⟩ _ Erdos132.IntegralReference.Page25.row532_consistent (by decide)
    Erdos132.NineProjective.Page38.row532_checked Erdos132.IntegralProjection.Page25.row532_checked
    align Erdos132.NineQuartetCensus.Page76.row532 Erdos132.NineQuartetCensus.Binding76.labels532 geometry counts Erdos132.NineQuartetCensus.Page76.row532_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row532_three

theorem row533_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8e5924ae4b2ca9471956c563688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row533.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower76.row533_checked
  have info : Erdos132.NineQuartetCensus.Binding76.geometry533.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry533.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry533.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding76.geometry533.circles=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry533.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding76.geometry533.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding76.row533_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row533 Erdos132.IntegralProjection.Page25.model533 Erdos132.IntegralProjection.Page25.old533 Erdos132.IntegralAnchor.Page76.row533 Erdos132.NineQuartetCensus.Binding76.geometry533
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page25.row533_consistent (by decide)
    Erdos132.NineProjective.Page38.row533_checked Erdos132.IntegralProjection.Page25.row533_checked
    align Erdos132.NineQuartetCensus.Page76.row533 Erdos132.NineQuartetCensus.Binding76.labels533 geometry counts Erdos132.NineQuartetCensus.Page76.row533_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row533_three

end Erdos132.NineQuartetCensus.Physical76
