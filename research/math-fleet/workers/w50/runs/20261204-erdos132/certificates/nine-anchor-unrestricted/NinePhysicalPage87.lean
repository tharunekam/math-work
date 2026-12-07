import NineCoreRealization
import NineLowerPage87
import NineQuartetPage87
import IntegralBindingPage29

namespace Erdos132.NineQuartetCensus.Physical87
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row593_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1002c460815981d30c2d82dc688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row593.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower87.row593_checked
  have info : Erdos132.NineQuartetCensus.Binding87.geometry593.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry593.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry593.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding87.geometry593.circles=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry593.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry593.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding87.row593_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row593 Erdos132.IntegralProjection.Page29.model593 Erdos132.IntegralProjection.Page29.old593 Erdos132.IntegralAnchor.Page87.row593 Erdos132.NineQuartetCensus.Binding87.geometry593
    ⟨1,3,360⟩ ⟨1,3,360⟩ _ Erdos132.IntegralReference.Page29.row593_consistent (by decide)
    Erdos132.NineProjective.Page43.row593_checked Erdos132.IntegralProjection.Page29.row593_checked
    align Erdos132.NineQuartetCensus.Page87.row593 Erdos132.NineQuartetCensus.Binding87.labels593 geometry counts Erdos132.NineQuartetCensus.Page87.row593_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row593_three

theorem row594_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1001074509d0d08ab6abadc688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row594.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower87.row594_checked
  have info : Erdos132.NineQuartetCensus.Binding87.geometry594.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry594.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry594.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding87.geometry594.circles=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry594.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry594.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding87.row594_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row594 Erdos132.IntegralProjection.Page29.model594 Erdos132.IntegralProjection.Page29.old594 Erdos132.IntegralAnchor.Page87.row594 Erdos132.NineQuartetCensus.Binding87.geometry594
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page29.row594_consistent (by decide)
    Erdos132.NineProjective.Page43.row594_checked Erdos132.IntegralProjection.Page29.row594_checked
    align Erdos132.NineQuartetCensus.Page87.row594 Erdos132.NineQuartetCensus.Binding87.labels594 geometry counts Erdos132.NineQuartetCensus.Page87.row594_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row594_three

theorem row596_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x928924623805b5c81c89911c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row596.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower87.row596_checked
  have info : Erdos132.NineQuartetCensus.Binding87.geometry596.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry596.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry596.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding87.geometry596.circles=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry596.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry596.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding87.row596_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row596 Erdos132.IntegralProjection.Page29.model596 Erdos132.IntegralProjection.Page29.old596 Erdos132.IntegralAnchor.Page87.row596 Erdos132.NineQuartetCensus.Binding87.geometry596
    ⟨1,2,2904⟩ ⟨1,2,2904⟩ _ Erdos132.IntegralReference.Page29.row596_consistent (by decide)
    Erdos132.NineProjective.Page43.row596_checked Erdos132.IntegralProjection.Page29.row596_checked
    align Erdos132.NineQuartetCensus.Page87.row596 Erdos132.NineQuartetCensus.Binding87.labels596 geometry counts Erdos132.NineQuartetCensus.Page87.row596_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row596_three

theorem row597_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4934907184c24c380caa411c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row597.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower87.row597_checked
  have info : Erdos132.NineQuartetCensus.Binding87.geometry597.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry597.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry597.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding87.geometry597.circles=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry597.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry597.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding87.row597_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row597 Erdos132.IntegralProjection.Page29.model597 Erdos132.IntegralProjection.Page29.old597 Erdos132.IntegralAnchor.Page87.row597 Erdos132.NineQuartetCensus.Binding87.geometry597
    ⟨1,2,1080⟩ ⟨1,2,1080⟩ _ Erdos132.IntegralReference.Page29.row597_consistent (by decide)
    Erdos132.NineProjective.Page43.row597_checked Erdos132.IntegralProjection.Page29.row597_checked
    align Erdos132.NineQuartetCensus.Page87.row597 Erdos132.NineQuartetCensus.Binding87.labels597 geometry counts Erdos132.NineQuartetCensus.Page87.row597_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row597_three

theorem row598_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x24164960965b02181172411c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row598.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower87.row598_checked
  have info : Erdos132.NineQuartetCensus.Binding87.geometry598.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry598.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry598.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding87.geometry598.circles=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry598.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding87.geometry598.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding87.row598_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row598 Erdos132.IntegralProjection.Page29.model598 Erdos132.IntegralProjection.Page29.old598 Erdos132.IntegralAnchor.Page87.row598 Erdos132.NineQuartetCensus.Binding87.geometry598
    ⟨1,2,360⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page29.row598_consistent (by decide)
    Erdos132.NineProjective.Page43.row598_checked Erdos132.IntegralProjection.Page29.row598_checked
    align Erdos132.NineQuartetCensus.Page87.row598 Erdos132.NineQuartetCensus.Binding87.labels598 geometry counts Erdos132.NineQuartetCensus.Page87.row598_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row598_three

end Erdos132.NineQuartetCensus.Physical87
