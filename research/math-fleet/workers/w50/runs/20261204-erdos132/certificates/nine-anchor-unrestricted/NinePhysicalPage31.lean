import NineCoreRealization
import NineLowerPage31
import NineQuartetPage31
import IntegralBindingPage10

namespace Erdos132.NineQuartetCensus.Physical31
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row233_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x4a20a205488c08422429a08b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row233.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower31.row233_checked
  have info : Erdos132.NineQuartetCensus.Binding31.geometry233.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry233.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry233.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding31.geometry233.circles=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry233.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry233.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding31.row233_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row233 Erdos132.IntegralProjection.Page10.model233 Erdos132.IntegralProjection.Page10.old233 Erdos132.IntegralAnchor.Page31.row233 Erdos132.NineQuartetCensus.Binding31.geometry233
    ⟨1,2,180⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page10.row233_consistent (by decide)
    Erdos132.NineProjective.Page15.row233_checked Erdos132.IntegralProjection.Page10.row233_checked
    align Erdos132.NineQuartetCensus.Page31.row233 Erdos132.NineQuartetCensus.Binding31.labels233 geometry counts Erdos132.NineQuartetCensus.Page31.row233_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row233_three

theorem row234_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8a1b2a2ec8aaaab2cd4d388b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row234.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower31.row234_checked
  have info : Erdos132.NineQuartetCensus.Binding31.geometry234.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry234.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry234.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding31.geometry234.circles=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry234.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry234.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding31.row234_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row234 Erdos132.IntegralProjection.Page10.model234 Erdos132.IntegralProjection.Page10.old234 Erdos132.IntegralAnchor.Page31.row234 Erdos132.NineQuartetCensus.Binding31.geometry234
    ⟨1,2,152460⟩ ⟨1,2,152460⟩ _ Erdos132.IntegralReference.Page10.row234_consistent (by decide)
    Erdos132.NineProjective.Page15.row234_checked Erdos132.IntegralProjection.Page10.row234_checked
    align Erdos132.NineQuartetCensus.Page31.row234 Erdos132.NineQuartetCensus.Binding31.labels234 geometry counts Erdos132.NineQuartetCensus.Page31.row234_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row234_three

theorem row235_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xae2b5a7148896a432daeb88b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row235.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower31.row235_checked
  have info : Erdos132.NineQuartetCensus.Binding31.geometry235.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry235.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry235.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding31.geometry235.circles=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry235.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry235.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding31.row235_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row235 Erdos132.IntegralProjection.Page10.model235 Erdos132.IntegralProjection.Page10.old235 Erdos132.IntegralAnchor.Page31.row235 Erdos132.NineQuartetCensus.Binding31.geometry235
    ⟨1,2,34020⟩ ⟨1,2,34020⟩ _ Erdos132.IntegralReference.Page10.row235_consistent (by decide)
    Erdos132.NineProjective.Page15.row235_checked Erdos132.IntegralProjection.Page10.row235_checked
    align Erdos132.NineQuartetCensus.Page31.row235 Erdos132.NineQuartetCensus.Binding31.labels235 geometry counts Erdos132.NineQuartetCensus.Page31.row235_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row235_three

theorem row236_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xd2600900261203ae39122cb448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row236.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower31.row236_checked
  have info : Erdos132.NineQuartetCensus.Binding31.geometry236.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry236.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry236.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding31.geometry236.circles=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry236.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry236.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding31.row236_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row236 Erdos132.IntegralProjection.Page10.model236 Erdos132.IntegralProjection.Page10.old236 Erdos132.IntegralAnchor.Page31.row236 Erdos132.NineQuartetCensus.Binding31.geometry236
    ⟨1,2,1584⟩ ⟨1,2,1584⟩ _ Erdos132.IntegralReference.Page10.row236_consistent (by decide)
    Erdos132.NineProjective.Page15.row236_checked Erdos132.IntegralProjection.Page10.row236_checked
    align Erdos132.NineQuartetCensus.Page31.row236 Erdos132.NineQuartetCensus.Binding31.labels236 geometry counts Erdos132.NineQuartetCensus.Page31.row236_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row236_three

theorem row237_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49269569275ba952d5254b0b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row237.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower31.row237_checked
  have info : Erdos132.NineQuartetCensus.Binding31.geometry237.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry237.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry237.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding31.geometry237.circles=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry237.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding31.geometry237.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding31.row237_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row237 Erdos132.IntegralProjection.Page10.model237 Erdos132.IntegralProjection.Page10.old237 Erdos132.IntegralAnchor.Page31.row237 Erdos132.NineQuartetCensus.Binding31.geometry237
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page10.row237_consistent (by decide)
    Erdos132.NineProjective.Page15.row237_checked Erdos132.IntegralProjection.Page10.row237_checked
    align Erdos132.NineQuartetCensus.Page31.row237 Erdos132.NineQuartetCensus.Binding31.labels237 geometry counts Erdos132.NineQuartetCensus.Page31.row237_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row237_three

end Erdos132.NineQuartetCensus.Physical31
