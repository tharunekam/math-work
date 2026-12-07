import NineCoreRealization
import NineLowerPage64
import NineQuartetPage64
import IntegralBindingPage21

namespace Erdos132.NineQuartetCensus.Physical64
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row442_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xacc349b6d8cdacc05a71c719688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row442.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower64.row442_checked
  have info : Erdos132.NineQuartetCensus.Binding64.geometry442.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry442.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry442.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding64.geometry442.circles=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry442.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry442.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding64.row442_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row442 Erdos132.IntegralProjection.Page21.model442 Erdos132.IntegralProjection.Page21.old442 Erdos132.IntegralAnchor.Page64.row442 Erdos132.NineQuartetCensus.Binding64.geometry442
    ⟨1,3,2430⟩ ⟨1,3,2430⟩ _ Erdos132.IntegralReference.Page21.row442_consistent (by decide)
    Erdos132.NineProjective.Page32.row442_checked Erdos132.IntegralProjection.Page21.row442_checked
    align Erdos132.NineQuartetCensus.Page64.row442 Erdos132.NineQuartetCensus.Binding64.labels442 geometry counts Erdos132.NineQuartetCensus.Page64.row442_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row442_three

theorem row443_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d76d618b4ba0d82164a061688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row443.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower64.row443_checked
  have info : Erdos132.NineQuartetCensus.Binding64.geometry443.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry443.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry443.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding64.geometry443.circles=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry443.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry443.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding64.row443_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row443 Erdos132.IntegralProjection.Page21.model443 Erdos132.IntegralProjection.Page21.old443 Erdos132.IntegralAnchor.Page64.row443 Erdos132.NineQuartetCensus.Binding64.geometry443
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page21.row443_consistent (by decide)
    Erdos132.NineProjective.Page32.row443_checked Erdos132.IntegralProjection.Page21.row443_checked
    align Erdos132.NineQuartetCensus.Page64.row443 Erdos132.NineQuartetCensus.Binding64.labels443 geometry counts Erdos132.NineQuartetCensus.Page64.row443_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row443_three

theorem row444_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9148e251384b48d8e144b461688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row444.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower64.row444_checked
  have info : Erdos132.NineQuartetCensus.Binding64.geometry444.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry444.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry444.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding64.geometry444.circles=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry444.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry444.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding64.row444_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row444 Erdos132.IntegralProjection.Page21.model444 Erdos132.IntegralProjection.Page21.old444 Erdos132.IntegralAnchor.Page64.row444 Erdos132.NineQuartetCensus.Binding64.geometry444
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page21.row444_consistent (by decide)
    Erdos132.NineProjective.Page32.row444_checked Erdos132.IntegralProjection.Page21.row444_checked
    align Erdos132.NineQuartetCensus.Page64.row444 Erdos132.NineQuartetCensus.Binding64.labels444 geometry counts Erdos132.NineQuartetCensus.Page64.row444_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row444_three

theorem row445_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x69d4daa954db74d26b66c461688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row445.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower64.row445_checked
  have info : Erdos132.NineQuartetCensus.Binding64.geometry445.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry445.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry445.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding64.geometry445.circles=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry445.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry445.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding64.row445_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row445 Erdos132.IntegralProjection.Page21.model445 Erdos132.IntegralProjection.Page21.old445 Erdos132.IntegralAnchor.Page64.row445 Erdos132.NineQuartetCensus.Binding64.geometry445
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page21.row445_consistent (by decide)
    Erdos132.NineProjective.Page32.row445_checked Erdos132.IntegralProjection.Page21.row445_checked
    align Erdos132.NineQuartetCensus.Page64.row445 Erdos132.NineQuartetCensus.Binding64.labels445 geometry counts Erdos132.NineQuartetCensus.Page64.row445_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row445_three

theorem row446_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dc6dc763b0b94ca6c64aa61688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page32.row446.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower64.row446_checked
  have info : Erdos132.NineQuartetCensus.Binding64.geometry446.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry446.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry446.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding64.geometry446.circles=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry446.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding64.geometry446.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding64.row446_checked
  exact realized_nine_core Erdos132.NineProjective.Page32.row446 Erdos132.IntegralProjection.Page21.model446 Erdos132.IntegralProjection.Page21.old446 Erdos132.IntegralAnchor.Page64.row446 Erdos132.NineQuartetCensus.Binding64.geometry446
    ⟨1,2,4860⟩ ⟨1,2,4860⟩ _ Erdos132.IntegralReference.Page21.row446_consistent (by decide)
    Erdos132.NineProjective.Page32.row446_checked Erdos132.IntegralProjection.Page21.row446_checked
    align Erdos132.NineQuartetCensus.Page64.row446 Erdos132.NineQuartetCensus.Binding64.labels446 geometry counts Erdos132.NineQuartetCensus.Page64.row446_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row446_three

end Erdos132.NineQuartetCensus.Physical64
