import NineCoreRealization
import NineLowerPage77
import NineQuartetPage77
import IntegralBindingPage25

namespace Erdos132.NineQuartetCensus.Physical77
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row534_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x924ae4b2b805903ac50a0a04688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row534.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower77.row534_checked
  have info : Erdos132.NineQuartetCensus.Binding77.geometry534.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry534.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry534.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding77.geometry534.circles=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry534.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry534.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding77.row534_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row534 Erdos132.IntegralProjection.Page25.model534 Erdos132.IntegralProjection.Page25.old534 Erdos132.IntegralAnchor.Page77.row534 Erdos132.NineQuartetCensus.Binding77.geometry534
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page25.row534_consistent (by decide)
    Erdos132.NineProjective.Page38.row534_checked Erdos132.IntegralProjection.Page25.row534_checked
    align Erdos132.NineQuartetCensus.Page77.row534 Erdos132.NineQuartetCensus.Binding77.labels534 geometry counts Erdos132.NineQuartetCensus.Page77.row534_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row534_three

theorem row535_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dd65d24bac3ac506874ca04688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row535.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower77.row535_checked
  have info : Erdos132.NineQuartetCensus.Binding77.geometry535.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry535.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry535.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding77.geometry535.circles=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry535.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry535.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding77.row535_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row535 Erdos132.IntegralProjection.Page25.model535 Erdos132.IntegralProjection.Page25.old535 Erdos132.IntegralAnchor.Page77.row535 Erdos132.NineQuartetCensus.Binding77.geometry535
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page25.row535_consistent (by decide)
    Erdos132.NineProjective.Page38.row535_checked Erdos132.IntegralProjection.Page25.row535_checked
    align Erdos132.NineQuartetCensus.Page77.row535 Erdos132.NineQuartetCensus.Binding77.labels535 geometry counts Erdos132.NineQuartetCensus.Page77.row535_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row535_three

theorem row536_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x91c6e592495d8026e0a2ca04688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row536.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower77.row536_checked
  have info : Erdos132.NineQuartetCensus.Binding77.geometry536.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry536.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry536.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding77.geometry536.circles=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry536.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry536.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding77.row536_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row536 Erdos132.IntegralProjection.Page25.model536 Erdos132.IntegralProjection.Page25.old536 Erdos132.IntegralAnchor.Page77.row536 Erdos132.NineQuartetCensus.Binding77.geometry536
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page25.row536_consistent (by decide)
    Erdos132.NineProjective.Page38.row536_checked Erdos132.IntegralProjection.Page25.row536_checked
    align Erdos132.NineQuartetCensus.Page77.row536 Erdos132.NineQuartetCensus.Binding77.labels536 geometry counts Erdos132.NineQuartetCensus.Page77.row536_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row536_three

theorem row537_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x921961b6180d221668304044688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row537.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower77.row537_checked
  have info : Erdos132.NineQuartetCensus.Binding77.geometry537.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry537.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry537.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding77.geometry537.circles=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry537.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry537.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding77.row537_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row537 Erdos132.IntegralProjection.Page25.model537 Erdos132.IntegralProjection.Page25.old537 Erdos132.IntegralAnchor.Page77.row537 Erdos132.NineQuartetCensus.Binding77.geometry537
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page25.row537_consistent (by decide)
    Erdos132.NineProjective.Page38.row537_checked Erdos132.IntegralProjection.Page25.row537_checked
    align Erdos132.NineQuartetCensus.Page77.row537 Erdos132.NineQuartetCensus.Binding77.labels537 geometry counts Erdos132.NineQuartetCensus.Page77.row537_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row537_three

theorem row538_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2ca65a4c2aa05089d444688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page38.row538.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower77.row538_checked
  have info : Erdos132.NineQuartetCensus.Binding77.geometry538.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry538.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry538.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding77.geometry538.circles=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry538.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding77.geometry538.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding77.row538_checked
  exact realized_nine_core Erdos132.NineProjective.Page38.row538 Erdos132.IntegralProjection.Page25.model538 Erdos132.IntegralProjection.Page25.old538 Erdos132.IntegralAnchor.Page77.row538 Erdos132.NineQuartetCensus.Binding77.geometry538
    ⟨1,3,2430⟩ ⟨1,3,2430⟩ _ Erdos132.IntegralReference.Page25.row538_consistent (by decide)
    Erdos132.NineProjective.Page38.row538_checked Erdos132.IntegralProjection.Page25.row538_checked
    align Erdos132.NineQuartetCensus.Page77.row538 Erdos132.NineQuartetCensus.Binding77.labels538 geometry counts Erdos132.NineQuartetCensus.Page77.row538_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row538_three

end Erdos132.NineQuartetCensus.Physical77
