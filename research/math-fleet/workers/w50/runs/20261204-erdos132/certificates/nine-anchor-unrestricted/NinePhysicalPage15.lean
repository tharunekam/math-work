import NineCoreRealization
import NineLowerPage15
import NineQuartetPage15
import IntegralBindingPage05

namespace Erdos132.NineQuartetCensus.Physical15
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row131_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d94db20b65205d02a70368a208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row131.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower15.row131_checked
  have info : Erdos132.NineQuartetCensus.Binding15.geometry131.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry131.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry131.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding15.geometry131.circles=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry131.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry131.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding15.row131_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row131 Erdos132.IntegralProjection.Page05.model131 Erdos132.IntegralProjection.Page05.old131 Erdos132.IntegralAnchor.Page15.row131 Erdos132.NineQuartetCensus.Binding15.geometry131
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page05.row131_consistent (by decide)
    Erdos132.NineProjective.Page07.row131_checked Erdos132.IntegralProjection.Page05.row131_checked
    align Erdos132.NineQuartetCensus.Page15.row131 Erdos132.NineQuartetCensus.Binding15.labels131 geometry counts Erdos132.NineQuartetCensus.Page15.row131_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row131_three

theorem row132_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6cb68a61075961d8d32882d2208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row132.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower15.row132_checked
  have info : Erdos132.NineQuartetCensus.Binding15.geometry132.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry132.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry132.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding15.geometry132.circles=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry132.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry132.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding15.row132_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row132 Erdos132.IntegralProjection.Page05.model132 Erdos132.IntegralProjection.Page05.old132 Erdos132.IntegralAnchor.Page15.row132 Erdos132.NineQuartetCensus.Binding15.geometry132
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page05.row132_consistent (by decide)
    Erdos132.NineProjective.Page07.row132_checked Erdos132.IntegralProjection.Page05.row132_checked
    align Erdos132.NineQuartetCensus.Page15.row132 Erdos132.NineQuartetCensus.Binding15.labels132 geometry counts Erdos132.NineQuartetCensus.Page15.row132_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row132_three

theorem row134_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb65a6db29b24aa945572051a208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row134.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower15.row134_checked
  have info : Erdos132.NineQuartetCensus.Binding15.geometry134.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry134.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry134.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding15.geometry134.circles=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry134.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry134.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding15.row134_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row134 Erdos132.IntegralProjection.Page05.model134 Erdos132.IntegralProjection.Page05.old134 Erdos132.IntegralAnchor.Page15.row134 Erdos132.NineQuartetCensus.Binding15.geometry134
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page05.row134_consistent (by decide)
    Erdos132.NineProjective.Page07.row134_checked Erdos132.IntegralProjection.Page05.row134_checked
    align Erdos132.NineQuartetCensus.Page15.row134 Erdos132.NineQuartetCensus.Binding15.labels134 geometry counts Erdos132.NineQuartetCensus.Page15.row134_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row134_three

theorem row135_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4d44928d425260c4626c571a208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row135.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower15.row135_checked
  have info : Erdos132.NineQuartetCensus.Binding15.geometry135.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry135.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry135.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding15.geometry135.circles=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry135.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry135.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding15.row135_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row135 Erdos132.IntegralProjection.Page05.model135 Erdos132.IntegralProjection.Page05.old135 Erdos132.IntegralAnchor.Page15.row135 Erdos132.NineQuartetCensus.Binding15.geometry135
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page05.row135_consistent (by decide)
    Erdos132.NineProjective.Page07.row135_checked Erdos132.IntegralProjection.Page05.row135_checked
    align Erdos132.NineQuartetCensus.Page15.row135 Erdos132.NineQuartetCensus.Binding15.labels135 geometry counts Erdos132.NineQuartetCensus.Page15.row135_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row135_three

theorem row137_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6cb69a6592d9690098303298408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row137.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower15.row137_checked
  have info : Erdos132.NineQuartetCensus.Binding15.geometry137.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry137.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry137.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding15.geometry137.circles=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry137.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding15.geometry137.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding15.row137_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row137 Erdos132.IntegralProjection.Page05.model137 Erdos132.IntegralProjection.Page05.old137 Erdos132.IntegralAnchor.Page15.row137 Erdos132.NineQuartetCensus.Binding15.geometry137
    ⟨1,2,180⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page05.row137_consistent (by decide)
    Erdos132.NineProjective.Page07.row137_checked Erdos132.IntegralProjection.Page05.row137_checked
    align Erdos132.NineQuartetCensus.Page15.row137 Erdos132.NineQuartetCensus.Binding15.labels137 geometry counts Erdos132.NineQuartetCensus.Page15.row137_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row137_three

end Erdos132.NineQuartetCensus.Physical15
