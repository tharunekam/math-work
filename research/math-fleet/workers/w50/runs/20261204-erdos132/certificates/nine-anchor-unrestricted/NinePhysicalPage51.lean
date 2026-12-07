import NineCoreRealization
import NineLowerPage51
import NineQuartetPage51
import IntegralBindingPage17

namespace Erdos132.NineQuartetCensus.Physical51
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row362_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db6598e54895147152e231a488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row362.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower51.row362_checked
  have info : Erdos132.NineQuartetCensus.Binding51.geometry362.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry362.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry362.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding51.geometry362.circles=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry362.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry362.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding51.row362_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row362 Erdos132.IntegralProjection.Page17.model362 Erdos132.IntegralProjection.Page17.old362 Erdos132.IntegralAnchor.Page51.row362 Erdos132.NineQuartetCensus.Binding51.geometry362
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page17.row362_consistent (by decide)
    Erdos132.NineProjective.Page25.row362_checked Erdos132.IntegralProjection.Page17.row362_checked
    align Erdos132.NineQuartetCensus.Page51.row362 Erdos132.NineQuartetCensus.Binding51.labels362 geometry counts Erdos132.NineQuartetCensus.Page51.row362_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row362_three

theorem row363_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x88a1088012a409886085291a488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row363.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower51.row363_checked
  have info : Erdos132.NineQuartetCensus.Binding51.geometry363.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry363.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry363.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding51.geometry363.circles=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry363.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry363.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding51.row363_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row363 Erdos132.IntegralProjection.Page17.model363 Erdos132.IntegralProjection.Page17.old363 Erdos132.IntegralAnchor.Page51.row363 Erdos132.NineQuartetCensus.Binding51.geometry363
    ⟨1,2,360⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page17.row363_consistent (by decide)
    Erdos132.NineProjective.Page25.row363_checked Erdos132.IntegralProjection.Page17.row363_checked
    align Erdos132.NineQuartetCensus.Page51.row363 Erdos132.NineQuartetCensus.Binding51.labels363 geometry counts Erdos132.NineQuartetCensus.Page51.row363_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row363_three

theorem row365_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x28128905a140a8560552883488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row365.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower51.row365_checked
  have info : Erdos132.NineQuartetCensus.Binding51.geometry365.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry365.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry365.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding51.geometry365.circles=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry365.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry365.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding51.row365_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row365 Erdos132.IntegralProjection.Page17.model365 Erdos132.IntegralProjection.Page17.old365 Erdos132.IntegralAnchor.Page51.row365 Erdos132.NineQuartetCensus.Binding51.geometry365
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page17.row365_consistent (by decide)
    Erdos132.NineProjective.Page25.row365_checked Erdos132.IntegralProjection.Page17.row365_checked
    align Erdos132.NineQuartetCensus.Page51.row365 Erdos132.NineQuartetCensus.Binding51.labels365 geometry counts Erdos132.NineQuartetCensus.Page51.row365_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row365_three

theorem row367_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x924565b2421296501451d103488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row367.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower51.row367_checked
  have info : Erdos132.NineQuartetCensus.Binding51.geometry367.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry367.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry367.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding51.geometry367.circles=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry367.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry367.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding51.row367_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row367 Erdos132.IntegralProjection.Page17.model367 Erdos132.IntegralProjection.Page17.old367 Erdos132.IntegralAnchor.Page51.row367 Erdos132.NineQuartetCensus.Binding51.geometry367
    ⟨1,2,24⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page17.row367_consistent (by decide)
    Erdos132.NineProjective.Page25.row367_checked Erdos132.IntegralProjection.Page17.row367_checked
    align Erdos132.NineQuartetCensus.Page51.row367 Erdos132.NineQuartetCensus.Binding51.labels367 geometry counts Erdos132.NineQuartetCensus.Page51.row367_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row367_three

theorem row370_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x914b248a4a921250a8a23b03488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page25.row370.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower51.row370_checked
  have info : Erdos132.NineQuartetCensus.Binding51.geometry370.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry370.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry370.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding51.geometry370.circles=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry370.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding51.geometry370.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding51.row370_checked
  exact realized_nine_core Erdos132.NineProjective.Page25.row370 Erdos132.IntegralProjection.Page17.model370 Erdos132.IntegralProjection.Page17.old370 Erdos132.IntegralAnchor.Page51.row370 Erdos132.NineQuartetCensus.Binding51.geometry370
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page17.row370_consistent (by decide)
    Erdos132.NineProjective.Page25.row370_checked Erdos132.IntegralProjection.Page17.row370_checked
    align Erdos132.NineQuartetCensus.Page51.row370 Erdos132.NineQuartetCensus.Binding51.labels370 geometry counts Erdos132.NineQuartetCensus.Page51.row370_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row370_three

end Erdos132.NineQuartetCensus.Physical51
