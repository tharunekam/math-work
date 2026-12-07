import NineCoreRealization
import NineLowerPage10
import NineQuartetPage10
import IntegralBindingPage03

namespace Erdos132.NineQuartetCensus.Physical10
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row89_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d88db043623820248762843440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row89.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower10.row89_checked
  have info : Erdos132.NineQuartetCensus.Binding10.geometry89.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry89.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry89.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding10.geometry89.circles=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry89.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry89.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding10.row89_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row89 Erdos132.IntegralProjection.Page03.model89 Erdos132.IntegralProjection.Page03.old89 Erdos132.IntegralAnchor.Page10.row89 Erdos132.NineQuartetCensus.Binding10.geometry89
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page03.row89_consistent (by decide)
    Erdos132.NineProjective.Page05.row89_checked Erdos132.IntegralProjection.Page03.row89_checked
    align Erdos132.NineQuartetCensus.Page10.row89 Erdos132.NineQuartetCensus.Binding10.labels89 geometry counts Erdos132.NineQuartetCensus.Page10.row89_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row89_three

theorem row90_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d3adbb587136140034c10c3440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row90.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower10.row90_checked
  have info : Erdos132.NineQuartetCensus.Binding10.geometry90.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry90.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry90.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding10.geometry90.circles=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry90.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry90.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding10.row90_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row90 Erdos132.IntegralProjection.Page03.model90 Erdos132.IntegralProjection.Page03.old90 Erdos132.IntegralAnchor.Page10.row90 Erdos132.NineQuartetCensus.Binding10.geometry90
    ⟨1,2,48⟩ ⟨1,2,48⟩ _ Erdos132.IntegralReference.Page03.row90_consistent (by decide)
    Erdos132.NineProjective.Page05.row90_checked Erdos132.IntegralProjection.Page03.row90_checked
    align Erdos132.NineQuartetCensus.Page10.row90 Erdos132.NineQuartetCensus.Binding10.labels90 geometry counts Erdos132.NineQuartetCensus.Page10.row90_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row90_three

theorem row94_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9215119242db664b114c850b440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row94.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower10.row94_checked
  have info : Erdos132.NineQuartetCensus.Binding10.geometry94.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry94.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry94.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding10.geometry94.circles=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry94.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry94.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding10.row94_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row94 Erdos132.IntegralProjection.Page03.model94 Erdos132.IntegralProjection.Page03.old94 Erdos132.IntegralAnchor.Page10.row94 Erdos132.NineQuartetCensus.Binding10.geometry94
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page03.row94_consistent (by decide)
    Erdos132.NineProjective.Page05.row94_checked Erdos132.IntegralProjection.Page03.row94_checked
    align Erdos132.NineQuartetCensus.Page10.row94 Erdos132.NineQuartetCensus.Binding10.labels94 geometry counts Erdos132.NineQuartetCensus.Page10.row94_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row94_three

theorem row95_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4536d20530c313a650e390b440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row95.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower10.row95_checked
  have info : Erdos132.NineQuartetCensus.Binding10.geometry95.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry95.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry95.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding10.geometry95.circles=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry95.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry95.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding10.row95_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row95 Erdos132.IntegralProjection.Page03.model95 Erdos132.IntegralProjection.Page03.old95 Erdos132.IntegralAnchor.Page10.row95 Erdos132.NineQuartetCensus.Binding10.geometry95
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page03.row95_consistent (by decide)
    Erdos132.NineProjective.Page05.row95_checked Erdos132.IntegralProjection.Page03.row95_checked
    align Erdos132.NineQuartetCensus.Page10.row95 Erdos132.NineQuartetCensus.Binding10.labels95 geometry counts Erdos132.NineQuartetCensus.Page10.row95_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row95_three

theorem row99_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x904925824a0464b513458853440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row99.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower10.row99_checked
  have info : Erdos132.NineQuartetCensus.Binding10.geometry99.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry99.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry99.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding10.geometry99.circles=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry99.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding10.geometry99.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding10.row99_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row99 Erdos132.IntegralProjection.Page03.model99 Erdos132.IntegralProjection.Page03.old99 Erdos132.IntegralAnchor.Page10.row99 Erdos132.NineQuartetCensus.Binding10.geometry99
    ⟨1,2,54⟩ ⟨1,2,54⟩ _ Erdos132.IntegralReference.Page03.row99_consistent (by decide)
    Erdos132.NineProjective.Page05.row99_checked Erdos132.IntegralProjection.Page03.row99_checked
    align Erdos132.NineQuartetCensus.Page10.row99 Erdos132.NineQuartetCensus.Binding10.labels99 geometry counts Erdos132.NineQuartetCensus.Page10.row99_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row99_three

end Erdos132.NineQuartetCensus.Physical10
