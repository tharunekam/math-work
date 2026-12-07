import NineCoreRealization
import NineLowerPage63
import NineQuartetPage63
import IntegralBindingPage21

namespace Erdos132.NineQuartetCensus.Physical63
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row435_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x11811908044a218b1b4a1651688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row435.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower63.row435_checked
  have info : Erdos132.NineQuartetCensus.Binding63.geometry435.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry435.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry435.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding63.geometry435.circles=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry435.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry435.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding63.row435_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row435 Erdos132.IntegralProjection.Page21.model435 Erdos132.IntegralProjection.Page21.old435 Erdos132.IntegralAnchor.Page63.row435 Erdos132.NineQuartetCensus.Binding63.geometry435
    ⟨1,2,8976⟩ ⟨1,2,8976⟩ _ Erdos132.IntegralReference.Page21.row435_consistent (by decide)
    Erdos132.NineProjective.Page31.row435_checked Erdos132.IntegralProjection.Page21.row435_checked
    align Erdos132.NineQuartetCensus.Page63.row435 Erdos132.NineQuartetCensus.Binding63.labels435 geometry counts Erdos132.NineQuartetCensus.Page63.row435_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row435_three

theorem row436_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x54542941500988da41311688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row436.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower63.row436_checked
  have info : Erdos132.NineQuartetCensus.Binding63.geometry436.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry436.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry436.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding63.geometry436.circles=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry436.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry436.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding63.row436_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row436 Erdos132.IntegralProjection.Page21.model436 Erdos132.IntegralProjection.Page21.old436 Erdos132.IntegralAnchor.Page63.row436 Erdos132.NineQuartetCensus.Binding63.geometry436
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page21.row436_consistent (by decide)
    Erdos132.NineProjective.Page31.row436_checked Erdos132.IntegralProjection.Page21.row436_checked
    align Erdos132.NineQuartetCensus.Page63.row436 Erdos132.NineQuartetCensus.Binding63.labels436 geometry counts Erdos132.NineQuartetCensus.Page63.row436_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row436_three

theorem row437_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6ab2a92554d54a2a1549311688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row437.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower63.row437_checked
  have info : Erdos132.NineQuartetCensus.Binding63.geometry437.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry437.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry437.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding63.geometry437.circles=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry437.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry437.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding63.row437_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row437 Erdos132.IntegralProjection.Page21.model437 Erdos132.IntegralProjection.Page21.old437 Erdos132.IntegralAnchor.Page63.row437 Erdos132.NineQuartetCensus.Binding63.geometry437
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page21.row437_consistent (by decide)
    Erdos132.NineProjective.Page31.row437_checked Erdos132.IntegralProjection.Page21.row437_checked
    align Erdos132.NineQuartetCensus.Page63.row437 Erdos132.NineQuartetCensus.Binding63.labels437 geometry counts Erdos132.NineQuartetCensus.Page63.row437_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row437_three

theorem row439_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90c965861324909b54651b11688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row439.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower63.row439_checked
  have info : Erdos132.NineQuartetCensus.Binding63.geometry439.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry439.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry439.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding63.geometry439.circles=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry439.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry439.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding63.row439_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row439 Erdos132.IntegralProjection.Page21.model439 Erdos132.IntegralProjection.Page21.old439 Erdos132.IntegralAnchor.Page63.row439 Erdos132.NineQuartetCensus.Binding63.geometry439
    ⟨1,3,480⟩ ⟨1,3,480⟩ _ Erdos132.IntegralReference.Page21.row439_consistent (by decide)
    Erdos132.NineProjective.Page31.row439_checked Erdos132.IntegralProjection.Page21.row439_checked
    align Erdos132.NineQuartetCensus.Page63.row439 Erdos132.NineQuartetCensus.Binding63.labels439 geometry counts Erdos132.NineQuartetCensus.Page63.row439_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row439_three

theorem row440_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9248a27112e350d0e2443459688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page31.row440.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower63.row440_checked
  have info : Erdos132.NineQuartetCensus.Binding63.geometry440.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry440.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry440.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding63.geometry440.circles=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry440.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding63.geometry440.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding63.row440_checked
  exact realized_nine_core Erdos132.NineProjective.Page31.row440 Erdos132.IntegralProjection.Page21.model440 Erdos132.IntegralProjection.Page21.old440 Erdos132.IntegralAnchor.Page63.row440 Erdos132.NineQuartetCensus.Binding63.geometry440
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page21.row440_consistent (by decide)
    Erdos132.NineProjective.Page31.row440_checked Erdos132.IntegralProjection.Page21.row440_checked
    align Erdos132.NineQuartetCensus.Page63.row440 Erdos132.NineQuartetCensus.Binding63.labels440 geometry counts Erdos132.NineQuartetCensus.Page63.row440_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row440_three

end Erdos132.NineQuartetCensus.Physical63
