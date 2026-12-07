import NineCoreRealization
import NineLowerPage13
import NineQuartetPage13
import IntegralBindingPage04

namespace Erdos132.NineQuartetCensus.Physical13
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row118_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x864a2172c8052216032d4163440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row118.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower13.row118_checked
  have info : Erdos132.NineQuartetCensus.Binding13.geometry118.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry118.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry118.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding13.geometry118.circles=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry118.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry118.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding13.row118_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row118 Erdos132.IntegralProjection.Page04.model118 Erdos132.IntegralProjection.Page04.old118 Erdos132.IntegralAnchor.Page13.row118 Erdos132.NineQuartetCensus.Binding13.geometry118
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page04.row118_consistent (by decide)
    Erdos132.NineProjective.Page06.row118_checked Erdos132.IntegralProjection.Page04.row118_checked
    align Erdos132.NineQuartetCensus.Page13.row118 Erdos132.NineQuartetCensus.Binding13.labels118 geometry counts Erdos132.NineQuartetCensus.Page13.row118_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row118_three

theorem row119_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24984996136996171d2d5763440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row119.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower13.row119_checked
  have info : Erdos132.NineQuartetCensus.Binding13.geometry119.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry119.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry119.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding13.geometry119.circles=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry119.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry119.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding13.row119_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row119 Erdos132.IntegralProjection.Page04.model119 Erdos132.IntegralProjection.Page04.old119 Erdos132.IntegralAnchor.Page13.row119 Erdos132.NineQuartetCensus.Binding13.geometry119
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page04.row119_consistent (by decide)
    Erdos132.NineProjective.Page06.row119_checked Erdos132.IntegralProjection.Page04.row119_checked
    align Erdos132.NineQuartetCensus.Page13.row119 Erdos132.NineQuartetCensus.Binding13.labels119 geometry counts Erdos132.NineQuartetCensus.Page13.row119_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row119_three

theorem row120_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24936b319b63a6166b320963440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row120.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower13.row120_checked
  have info : Erdos132.NineQuartetCensus.Binding13.geometry120.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry120.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry120.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding13.geometry120.circles=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry120.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry120.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding13.row120_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row120 Erdos132.IntegralProjection.Page04.model120 Erdos132.IntegralProjection.Page04.old120 Erdos132.IntegralAnchor.Page13.row120 Erdos132.NineQuartetCensus.Binding13.geometry120
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page04.row120_consistent (by decide)
    Erdos132.NineProjective.Page06.row120_checked Erdos132.IntegralProjection.Page04.row120_checked
    align Erdos132.NineQuartetCensus.Page13.row120 Erdos132.NineQuartetCensus.Binding13.labels120 geometry counts Erdos132.NineQuartetCensus.Page13.row120_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row120_three

theorem row121_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x492a6a26a52a35494a8e9963440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row121.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower13.row121_checked
  have info : Erdos132.NineQuartetCensus.Binding13.geometry121.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry121.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry121.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding13.geometry121.circles=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry121.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry121.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding13.row121_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row121 Erdos132.IntegralProjection.Page04.model121 Erdos132.IntegralProjection.Page04.old121 Erdos132.IntegralAnchor.Page13.row121 Erdos132.NineQuartetCensus.Binding13.geometry121
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page04.row121_consistent (by decide)
    Erdos132.NineProjective.Page06.row121_checked Erdos132.IntegralProjection.Page04.row121_checked
    align Erdos132.NineQuartetCensus.Page13.row121 Erdos132.NineQuartetCensus.Binding13.labels121 geometry counts Erdos132.NineQuartetCensus.Page13.row121_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row121_three

theorem row122_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6ab6d4694d346b0d32428ca008 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row122.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower13.row122_checked
  have info : Erdos132.NineQuartetCensus.Binding13.geometry122.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry122.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry122.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding13.geometry122.circles=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry122.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding13.geometry122.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding13.row122_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row122 Erdos132.IntegralProjection.Page04.model122 Erdos132.IntegralProjection.Page04.old122 Erdos132.IntegralAnchor.Page13.row122 Erdos132.NineQuartetCensus.Binding13.geometry122
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page04.row122_consistent (by decide)
    Erdos132.NineProjective.Page06.row122_checked Erdos132.IntegralProjection.Page04.row122_checked
    align Erdos132.NineQuartetCensus.Page13.row122 Erdos132.NineQuartetCensus.Binding13.labels122 geometry counts Erdos132.NineQuartetCensus.Page13.row122_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row122_three

end Erdos132.NineQuartetCensus.Physical13
