import NineCoreRealization
import NineLowerPage89
import NineQuartetPage89
import IntegralBindingPage29

namespace Erdos132.NineQuartetCensus.Physical89
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row604_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa65b2d414a8c36211229c464688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row604.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower89.row604_checked
  have info : Erdos132.NineQuartetCensus.Binding89.geometry604.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry604.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry604.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding89.geometry604.circles=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry604.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry604.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding89.row604_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row604 Erdos132.IntegralProjection.Page29.model604 Erdos132.IntegralProjection.Page29.old604 Erdos132.IntegralAnchor.Page89.row604 Erdos132.NineQuartetCensus.Binding89.geometry604
    ⟨1,3,2430⟩ ⟨1,3,2430⟩ _ Erdos132.IntegralReference.Page29.row604_consistent (by decide)
    Erdos132.NineProjective.Page44.row604_checked Erdos132.IntegralProjection.Page29.row604_checked
    align Erdos132.NineQuartetCensus.Page89.row604 Erdos132.NineQuartetCensus.Binding89.labels604 geometry counts Erdos132.NineQuartetCensus.Page89.row604_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row604_three

theorem row605_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6c36da85ba13ac40d14cc664688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row605.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower89.row605_checked
  have info : Erdos132.NineQuartetCensus.Binding89.geometry605.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry605.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry605.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding89.geometry605.circles=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry605.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry605.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding89.row605_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row605 Erdos132.IntegralProjection.Page29.model605 Erdos132.IntegralProjection.Page29.old605 Erdos132.IntegralAnchor.Page89.row605 Erdos132.NineQuartetCensus.Binding89.geometry605
    ⟨1,2,18⟩ ⟨1,2,18⟩ _ Erdos132.IntegralReference.Page29.row605_consistent (by decide)
    Erdos132.NineProjective.Page44.row605_checked Erdos132.IntegralProjection.Page29.row605_checked
    align Erdos132.NineQuartetCensus.Page89.row605 Erdos132.NineQuartetCensus.Binding89.labels605 geometry counts Erdos132.NineQuartetCensus.Page89.row605_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row605_three

theorem row606_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db0db09a0c06d282449d0a4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row606.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower89.row606_checked
  have info : Erdos132.NineQuartetCensus.Binding89.geometry606.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry606.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry606.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding89.geometry606.circles=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry606.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry606.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding89.row606_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row606 Erdos132.IntegralProjection.Page29.model606 Erdos132.IntegralProjection.Page29.old606 Erdos132.IntegralAnchor.Page89.row606 Erdos132.NineQuartetCensus.Binding89.geometry606
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page29.row606_consistent (by decide)
    Erdos132.NineProjective.Page44.row606_checked Erdos132.IntegralProjection.Page29.row606_checked
    align Erdos132.NineQuartetCensus.Page89.row606 Erdos132.NineQuartetCensus.Binding89.labels606 geometry counts Erdos132.NineQuartetCensus.Page89.row606_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row606_three

theorem row607_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4ab2aa6ab11aec854a992a4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row607.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower89.row607_checked
  have info : Erdos132.NineQuartetCensus.Binding89.geometry607.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry607.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry607.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding89.geometry607.circles=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry607.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry607.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding89.row607_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row607 Erdos132.IntegralProjection.Page29.model607 Erdos132.IntegralProjection.Page29.old607 Erdos132.IntegralAnchor.Page89.row607 Erdos132.NineQuartetCensus.Binding89.geometry607
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page29.row607_consistent (by decide)
    Erdos132.NineProjective.Page44.row607_checked Erdos132.IntegralProjection.Page29.row607_checked
    align Erdos132.NineQuartetCensus.Page89.row607 Erdos132.NineQuartetCensus.Binding89.labels607 geometry counts Erdos132.NineQuartetCensus.Page89.row607_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row607_three

theorem row608_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4921140a041c418a2b5190e4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page44.row608.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower89.row608_checked
  have info : Erdos132.NineQuartetCensus.Binding89.geometry608.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry608.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry608.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding89.geometry608.circles=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry608.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding89.geometry608.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding89.row608_checked
  exact realized_nine_core Erdos132.NineProjective.Page44.row608 Erdos132.IntegralProjection.Page29.model608 Erdos132.IntegralProjection.Page29.old608 Erdos132.IntegralAnchor.Page89.row608 Erdos132.NineQuartetCensus.Binding89.geometry608
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page29.row608_consistent (by decide)
    Erdos132.NineProjective.Page44.row608_checked Erdos132.IntegralProjection.Page29.row608_checked
    align Erdos132.NineQuartetCensus.Page89.row608 Erdos132.NineQuartetCensus.Binding89.labels608 geometry counts Erdos132.NineQuartetCensus.Page89.row608_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row608_three

end Erdos132.NineQuartetCensus.Physical89
