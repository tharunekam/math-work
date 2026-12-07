import NineCoreRealization
import NineLowerPage61
import NineQuartetPage61
import IntegralBindingPage20

namespace Erdos132.NineQuartetCensus.Physical61
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row424_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x321921804b64165b0864a301688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row424.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower61.row424_checked
  have info : Erdos132.NineQuartetCensus.Binding61.geometry424.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry424.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry424.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding61.geometry424.circles=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry424.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry424.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding61.row424_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row424 Erdos132.IntegralProjection.Page20.model424 Erdos132.IntegralProjection.Page20.old424 Erdos132.IntegralAnchor.Page61.row424 Erdos132.NineQuartetCensus.Binding61.geometry424
    ⟨1,2,24⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page20.row424_consistent (by decide)
    Erdos132.NineProjective.Page30.row424_checked Erdos132.IntegralProjection.Page20.row424_checked
    align Erdos132.NineQuartetCensus.Page61.row424 Erdos132.NineQuartetCensus.Binding61.labels424 geometry counts Erdos132.NineQuartetCensus.Page61.row424_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row424_three

theorem row425_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d72d76bae3b4c908aca301688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row425.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower61.row425_checked
  have info : Erdos132.NineQuartetCensus.Binding61.geometry425.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry425.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry425.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding61.geometry425.circles=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry425.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry425.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding61.row425_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row425 Erdos132.IntegralProjection.Page20.model425 Erdos132.IntegralProjection.Page20.old425 Erdos132.IntegralAnchor.Page61.row425 Erdos132.NineQuartetCensus.Binding61.geometry425
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page20.row425_consistent (by decide)
    Erdos132.NineProjective.Page30.row425_checked Erdos132.IntegralProjection.Page20.row425_checked
    align Erdos132.NineQuartetCensus.Page61.row425 Erdos132.NineQuartetCensus.Binding61.labels425 geometry counts Erdos132.NineQuartetCensus.Page61.row425_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row425_three

theorem row426_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x929908924a24108a6084b901688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row426.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower61.row426_checked
  have info : Erdos132.NineQuartetCensus.Binding61.geometry426.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry426.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry426.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding61.geometry426.circles=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry426.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry426.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding61.row426_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row426 Erdos132.IntegralProjection.Page20.model426 Erdos132.IntegralProjection.Page20.old426 Erdos132.IntegralAnchor.Page61.row426 Erdos132.NineQuartetCensus.Binding61.geometry426
    ⟨1,2,48⟩ ⟨1,2,48⟩ _ Erdos132.IntegralReference.Page20.row426_consistent (by decide)
    Erdos132.NineProjective.Page30.row426_checked Erdos132.IntegralProjection.Page20.row426_checked
    align Erdos132.NineQuartetCensus.Page61.row426 Erdos132.NineQuartetCensus.Binding61.labels426 geometry counts Erdos132.NineQuartetCensus.Page61.row426_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row426_three

theorem row427_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d16916d040b4c260a1c901688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row427.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower61.row427_checked
  have info : Erdos132.NineQuartetCensus.Binding61.geometry427.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry427.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry427.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding61.geometry427.circles=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry427.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry427.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding61.row427_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row427 Erdos132.IntegralProjection.Page20.model427 Erdos132.IntegralProjection.Page20.old427 Erdos132.IntegralAnchor.Page61.row427 Erdos132.NineQuartetCensus.Binding61.geometry427
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page20.row427_consistent (by decide)
    Erdos132.NineProjective.Page30.row427_checked Erdos132.IntegralProjection.Page20.row427_checked
    align Erdos132.NineQuartetCensus.Page61.row427 Erdos132.NineQuartetCensus.Binding61.labels427 geometry counts Erdos132.NineQuartetCensus.Page61.row427_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row427_three

theorem row428_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49255508d220a8c844a53809688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page30.row428.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower61.row428_checked
  have info : Erdos132.NineQuartetCensus.Binding61.geometry428.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry428.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry428.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding61.geometry428.circles=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry428.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding61.geometry428.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding61.row428_checked
  exact realized_nine_core Erdos132.NineProjective.Page30.row428 Erdos132.IntegralProjection.Page20.model428 Erdos132.IntegralProjection.Page20.old428 Erdos132.IntegralAnchor.Page61.row428 Erdos132.NineQuartetCensus.Binding61.geometry428
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page20.row428_consistent (by decide)
    Erdos132.NineProjective.Page30.row428_checked Erdos132.IntegralProjection.Page20.row428_checked
    align Erdos132.NineQuartetCensus.Page61.row428 Erdos132.NineQuartetCensus.Binding61.labels428 geometry counts Erdos132.NineQuartetCensus.Page61.row428_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row428_three

end Erdos132.NineQuartetCensus.Physical61
