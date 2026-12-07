import NineCoreRealization
import NineLowerPage75
import NineQuartetPage75
import IntegralBindingPage25

namespace Erdos132.NineQuartetCensus.Physical75
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row519_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da05ae876515b10394a823688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row519.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower75.row519_checked
  have info : Erdos132.NineQuartetCensus.Binding75.geometry519.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry519.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry519.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding75.geometry519.circles=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry519.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry519.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding75.row519_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row519 Erdos132.IntegralProjection.Page25.model519 Erdos132.IntegralProjection.Page25.old519 Erdos132.IntegralAnchor.Page75.row519 Erdos132.NineQuartetCensus.Binding75.geometry519
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page25.row519_consistent (by decide)
    Erdos132.NineProjective.Page37.row519_checked Erdos132.IntegralProjection.Page25.row519_checked
    align Erdos132.NineQuartetCensus.Page75.row519 Erdos132.NineQuartetCensus.Binding75.labels519 geometry counts Erdos132.NineQuartetCensus.Page75.row519_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row519_three

theorem row521_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4e10922ca044a9068505b863688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row521.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower75.row521_checked
  have info : Erdos132.NineQuartetCensus.Binding75.geometry521.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry521.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry521.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding75.geometry521.circles=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry521.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry521.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding75.row521_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row521 Erdos132.IntegralProjection.Page25.model521 Erdos132.IntegralProjection.Page25.old521 Erdos132.IntegralAnchor.Page75.row521 Erdos132.NineQuartetCensus.Binding75.geometry521
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page25.row521_consistent (by decide)
    Erdos132.NineProjective.Page37.row521_checked Erdos132.IntegralProjection.Page25.row521_checked
    align Erdos132.NineQuartetCensus.Page75.row521 Erdos132.NineQuartetCensus.Binding75.labels521 geometry counts Erdos132.NineQuartetCensus.Page75.row521_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row521_three

theorem row523_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9242a432230991a69d8482a3688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row523.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower75.row523_checked
  have info : Erdos132.NineQuartetCensus.Binding75.geometry523.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry523.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry523.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding75.geometry523.circles=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry523.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry523.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding75.row523_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row523 Erdos132.IntegralProjection.Page25.model523 Erdos132.IntegralProjection.Page25.old523 Erdos132.IntegralAnchor.Page75.row523 Erdos132.NineQuartetCensus.Binding75.geometry523
    ⟨1,2,4410⟩ ⟨1,2,4410⟩ _ Erdos132.IntegralReference.Page25.row523_consistent (by decide)
    Erdos132.NineProjective.Page37.row523_checked Erdos132.IntegralProjection.Page25.row523_checked
    align Erdos132.NineQuartetCensus.Page75.row523 Erdos132.NineQuartetCensus.Binding75.labels523 geometry counts Erdos132.NineQuartetCensus.Page75.row523_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row523_three

theorem row524_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x9248943228598947118532a3688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row524.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower75.row524_checked
  have info : Erdos132.NineQuartetCensus.Binding75.geometry524.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry524.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry524.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding75.geometry524.circles=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry524.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry524.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding75.row524_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row524 Erdos132.IntegralProjection.Page25.model524 Erdos132.IntegralProjection.Page25.old524 Erdos132.IntegralAnchor.Page75.row524 Erdos132.NineQuartetCensus.Binding75.geometry524
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page25.row524_consistent (by decide)
    Erdos132.NineProjective.Page37.row524_checked Erdos132.IntegralProjection.Page25.row524_checked
    align Erdos132.NineQuartetCensus.Page75.row524 Erdos132.NineQuartetCensus.Binding75.labels524 geometry counts Erdos132.NineQuartetCensus.Page75.row524_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row524_three

theorem row525_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da212d98c985d70b32b2e3688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page37.row525.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower75.row525_checked
  have info : Erdos132.NineQuartetCensus.Binding75.geometry525.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry525.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry525.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding75.geometry525.circles=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry525.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding75.geometry525.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding75.row525_checked
  exact realized_nine_core Erdos132.NineProjective.Page37.row525 Erdos132.IntegralProjection.Page25.model525 Erdos132.IntegralProjection.Page25.old525 Erdos132.IntegralAnchor.Page75.row525 Erdos132.NineQuartetCensus.Binding75.geometry525
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page25.row525_consistent (by decide)
    Erdos132.NineProjective.Page37.row525_checked Erdos132.IntegralProjection.Page25.row525_checked
    align Erdos132.NineQuartetCensus.Page75.row525 Erdos132.NineQuartetCensus.Binding75.labels525 geometry counts Erdos132.NineQuartetCensus.Page75.row525_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row525_three

end Erdos132.NineQuartetCensus.Physical75
