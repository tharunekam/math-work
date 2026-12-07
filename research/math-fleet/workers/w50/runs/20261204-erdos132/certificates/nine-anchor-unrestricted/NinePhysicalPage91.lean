import NineCoreRealization
import NineLowerPage91
import NineQuartetPage91
import IntegralBindingPage30

namespace Erdos132.NineQuartetCensus.Physical91
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row617_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xaada2a345a8d40228224d22c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row617.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower91.row617_checked
  have info : Erdos132.NineQuartetCensus.Binding91.geometry617.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry617.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry617.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding91.geometry617.circles=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry617.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry617.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding91.row617_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row617 Erdos132.IntegralProjection.Page30.model617 Erdos132.IntegralProjection.Page30.old617 Erdos132.IntegralAnchor.Page91.row617 Erdos132.NineQuartetCensus.Binding91.geometry617
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page30.row617_consistent (by decide)
    Erdos132.NineProjective.Page45.row617_checked Erdos132.IntegralProjection.Page30.row617_checked
    align Erdos132.NineQuartetCensus.Page91.row617 Erdos132.NineQuartetCensus.Binding91.labels617 geometry counts Erdos132.NineQuartetCensus.Page91.row617_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row617_three

theorem row618_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92482089402a12854546342c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row618.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower91.row618_checked
  have info : Erdos132.NineQuartetCensus.Binding91.geometry618.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry618.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry618.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding91.geometry618.circles=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry618.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry618.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding91.row618_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row618 Erdos132.IntegralProjection.Page30.model618 Erdos132.IntegralProjection.Page30.old618 Erdos132.IntegralAnchor.Page91.row618 Erdos132.NineQuartetCensus.Binding91.geometry618
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page30.row618_consistent (by decide)
    Erdos132.NineProjective.Page45.row618_checked Erdos132.IntegralProjection.Page30.row618_checked
    align Erdos132.NineQuartetCensus.Page91.row618 Erdos132.NineQuartetCensus.Binding91.labels618 geometry counts Erdos132.NineQuartetCensus.Page91.row618_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row618_three

theorem row619_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db62b018ae30ec104aca82c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row619.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower91.row619_checked
  have info : Erdos132.NineQuartetCensus.Binding91.geometry619.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry619.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry619.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding91.geometry619.circles=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry619.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry619.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding91.row619_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row619 Erdos132.IntegralProjection.Page30.model619 Erdos132.IntegralProjection.Page30.old619 Erdos132.IntegralAnchor.Page91.row619 Erdos132.NineQuartetCensus.Binding91.geometry619
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page30.row619_consistent (by decide)
    Erdos132.NineProjective.Page45.row619_checked Erdos132.IntegralProjection.Page30.row619_checked
    align Erdos132.NineQuartetCensus.Page91.row619 Erdos132.NineQuartetCensus.Binding91.labels619 geometry counts Erdos132.NineQuartetCensus.Page91.row619_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row619_three

theorem row620_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x249208348a4520494181d82c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row620.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower91.row620_checked
  have info : Erdos132.NineQuartetCensus.Binding91.geometry620.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry620.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry620.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding91.geometry620.circles=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry620.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry620.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding91.row620_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row620 Erdos132.IntegralProjection.Page30.model620 Erdos132.IntegralProjection.Page30.old620 Erdos132.IntegralAnchor.Page91.row620 Erdos132.NineQuartetCensus.Binding91.geometry620
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page30.row620_consistent (by decide)
    Erdos132.NineProjective.Page45.row620_checked Erdos132.IntegralProjection.Page30.row620_checked
    align Erdos132.NineQuartetCensus.Page91.row620 Erdos132.NineQuartetCensus.Binding91.labels620 geometry counts Erdos132.NineQuartetCensus.Page91.row620_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row620_three

theorem row621_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9208c48206ec62d8c5945a2c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row621.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower91.row621_checked
  have info : Erdos132.NineQuartetCensus.Binding91.geometry621.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry621.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry621.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding91.geometry621.circles=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry621.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding91.geometry621.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding91.row621_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row621 Erdos132.IntegralProjection.Page30.model621 Erdos132.IntegralProjection.Page30.old621 Erdos132.IntegralAnchor.Page91.row621 Erdos132.NineQuartetCensus.Binding91.geometry621
    ⟨1,2,900⟩ ⟨1,2,900⟩ _ Erdos132.IntegralReference.Page30.row621_consistent (by decide)
    Erdos132.NineProjective.Page45.row621_checked Erdos132.IntegralProjection.Page30.row621_checked
    align Erdos132.NineQuartetCensus.Page91.row621 Erdos132.NineQuartetCensus.Binding91.labels621 geometry counts Erdos132.NineQuartetCensus.Page91.row621_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row621_three

end Erdos132.NineQuartetCensus.Physical91
