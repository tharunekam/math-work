import NineCoreRealization
import NineLowerPage86
import NineQuartetPage86
import IntegralBindingPage28

namespace Erdos132.NineQuartetCensus.Physical86
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row587_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x49229028a0da20a01171305c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row587.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower86.row587_checked
  have info : Erdos132.NineQuartetCensus.Binding86.geometry587.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry587.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry587.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding86.geometry587.circles=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry587.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry587.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding86.row587_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row587 Erdos132.IntegralProjection.Page28.model587 Erdos132.IntegralProjection.Page28.old587 Erdos132.IntegralAnchor.Page86.row587 Erdos132.NineQuartetCensus.Binding86.geometry587
    ⟨1,2,360⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page28.row587_consistent (by decide)
    Erdos132.NineProjective.Page43.row587_checked Erdos132.IntegralProjection.Page28.row587_checked
    align Erdos132.NineQuartetCensus.Page86.row587 Erdos132.NineQuartetCensus.Binding86.labels587 geometry counts Erdos132.NineQuartetCensus.Page86.row587_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row587_three

theorem row589_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x85349064204aa22698a4885c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row589.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower86.row589_checked
  have info : Erdos132.NineQuartetCensus.Binding86.geometry589.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry589.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry589.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding86.geometry589.circles=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry589.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry589.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding86.row589_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row589 Erdos132.IntegralProjection.Page28.model589 Erdos132.IntegralProjection.Page28.old589 Erdos132.IntegralAnchor.Page86.row589 Erdos132.NineQuartetCensus.Binding86.geometry589
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page28.row589_consistent (by decide)
    Erdos132.NineProjective.Page43.row589_checked Erdos132.IntegralProjection.Page28.row589_checked
    align Erdos132.NineQuartetCensus.Page86.row589 Erdos132.NineQuartetCensus.Binding86.labels589 geometry counts Erdos132.NineQuartetCensus.Page86.row589_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row589_three

theorem row590_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x92462072402091261c69009c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row590.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower86.row590_checked
  have info : Erdos132.NineQuartetCensus.Binding86.geometry590.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry590.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry590.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding86.geometry590.circles=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry590.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry590.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding86.row590_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row590 Erdos132.IntegralProjection.Page28.model590 Erdos132.IntegralProjection.Page28.old590 Erdos132.IntegralAnchor.Page86.row590 Erdos132.NineQuartetCensus.Binding86.geometry590
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page28.row590_consistent (by decide)
    Erdos132.NineProjective.Page43.row590_checked Erdos132.IntegralProjection.Page28.row590_checked
    align Erdos132.NineQuartetCensus.Page86.row590 Erdos132.NineQuartetCensus.Binding86.labels590 geometry counts Erdos132.NineQuartetCensus.Page86.row590_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row590_three

theorem row591_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xd969aa418a008b86429c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row591.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower86.row591_checked
  have info : Erdos132.NineQuartetCensus.Binding86.geometry591.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry591.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry591.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding86.geometry591.circles=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry591.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry591.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding86.row591_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row591 Erdos132.IntegralProjection.Page28.model591 Erdos132.IntegralProjection.Page28.old591 Erdos132.IntegralAnchor.Page86.row591 Erdos132.NineQuartetCensus.Binding86.geometry591
    ⟨1,2,17952⟩ ⟨1,2,17952⟩ _ Erdos132.IntegralReference.Page28.row591_consistent (by decide)
    Erdos132.NineProjective.Page43.row591_checked Erdos132.IntegralProjection.Page28.row591_checked
    align Erdos132.NineQuartetCensus.Page86.row591 Erdos132.NineQuartetCensus.Binding86.labels591 geometry counts Erdos132.NineQuartetCensus.Page86.row591_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row591_three

theorem row592_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92476571d88394275a70aa9c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page43.row592.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower86.row592_checked
  have info : Erdos132.NineQuartetCensus.Binding86.geometry592.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry592.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry592.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding86.geometry592.circles=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry592.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding86.geometry592.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding86.row592_checked
  exact realized_nine_core Erdos132.NineProjective.Page43.row592 Erdos132.IntegralProjection.Page28.model592 Erdos132.IntegralProjection.Page28.old592 Erdos132.IntegralAnchor.Page86.row592 Erdos132.NineQuartetCensus.Binding86.geometry592
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page28.row592_consistent (by decide)
    Erdos132.NineProjective.Page43.row592_checked Erdos132.IntegralProjection.Page28.row592_checked
    align Erdos132.NineQuartetCensus.Page86.row592 Erdos132.NineQuartetCensus.Binding86.labels592 geometry counts Erdos132.NineQuartetCensus.Page86.row592_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row592_three

end Erdos132.NineQuartetCensus.Physical86
