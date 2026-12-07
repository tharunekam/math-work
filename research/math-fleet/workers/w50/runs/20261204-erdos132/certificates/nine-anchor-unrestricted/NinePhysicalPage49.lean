import NineCoreRealization
import NineLowerPage49
import NineQuartetPage49
import IntegralBindingPage16

namespace Erdos132.NineQuartetCensus.Physical49
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row347_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d36b36d2c976b0e9108818488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row347.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower49.row347_checked
  have info : Erdos132.NineQuartetCensus.Binding49.geometry347.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry347.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry347.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding49.geometry347.circles=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry347.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry347.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding49.row347_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row347 Erdos132.IntegralProjection.Page16.model347 Erdos132.IntegralProjection.Page16.old347 Erdos132.IntegralAnchor.Page49.row347 Erdos132.NineQuartetCensus.Binding49.geometry347
    ⟨1,2,3150⟩ ⟨1,2,3150⟩ _ Erdos132.IntegralReference.Page16.row347_consistent (by decide)
    Erdos132.NineProjective.Page24.row347_checked Erdos132.IntegralProjection.Page16.row347_checked
    align Erdos132.NineQuartetCensus.Page49.row347 Erdos132.NineQuartetCensus.Binding49.labels347 geometry counts Erdos132.NineQuartetCensus.Page49.row347_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row347_three

theorem row348_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d56d52c5529688ac143818488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row348.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower49.row348_checked
  have info : Erdos132.NineQuartetCensus.Binding49.geometry348.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry348.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry348.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding49.geometry348.circles=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry348.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry348.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding49.row348_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row348 Erdos132.IntegralProjection.Page16.model348 Erdos132.IntegralProjection.Page16.old348 Erdos132.IntegralAnchor.Page49.row348 Erdos132.NineQuartetCensus.Binding49.geometry348
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page16.row348_consistent (by decide)
    Erdos132.NineProjective.Page24.row348_checked Erdos132.IntegralProjection.Page16.row348_checked
    align Erdos132.NineQuartetCensus.Page49.row348 Erdos132.NineQuartetCensus.Binding49.labels348 geometry counts Erdos132.NineQuartetCensus.Page49.row348_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row348_three

theorem row350_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x61b28b7588d22c0350323041488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row350.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower49.row350_checked
  have info : Erdos132.NineQuartetCensus.Binding49.geometry350.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry350.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry350.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding49.geometry350.circles=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry350.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry350.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding49.row350_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row350 Erdos132.IntegralProjection.Page16.model350 Erdos132.IntegralProjection.Page16.old350 Erdos132.IntegralAnchor.Page49.row350 Erdos132.NineQuartetCensus.Binding49.geometry350
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page16.row350_consistent (by decide)
    Erdos132.NineProjective.Page24.row350_checked Erdos132.IntegralProjection.Page16.row350_checked
    align Erdos132.NineQuartetCensus.Page49.row350 Erdos132.NineQuartetCensus.Binding49.labels350 geometry counts Erdos132.NineQuartetCensus.Page49.row350_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row350_three

theorem row352_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4ca6d371a15b41d8d944a6c9488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row352.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower49.row352_checked
  have info : Erdos132.NineQuartetCensus.Binding49.geometry352.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry352.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry352.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding49.geometry352.circles=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry352.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry352.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding49.row352_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row352 Erdos132.IntegralProjection.Page16.model352 Erdos132.IntegralProjection.Page16.old352 Erdos132.IntegralAnchor.Page49.row352 Erdos132.NineQuartetCensus.Binding49.geometry352
    ⟨1,2,60⟩ ⟨1,2,60⟩ _ Erdos132.IntegralReference.Page16.row352_consistent (by decide)
    Erdos132.NineProjective.Page24.row352_checked Erdos132.IntegralProjection.Page16.row352_checked
    align Erdos132.NineQuartetCensus.Page49.row352 Erdos132.NineQuartetCensus.Binding49.labels352 geometry counts Erdos132.NineQuartetCensus.Page49.row352_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row352_three

theorem row353_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb418cb85941345021344a0d1488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page24.row353.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower49.row353_checked
  have info : Erdos132.NineQuartetCensus.Binding49.geometry353.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry353.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry353.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding49.geometry353.circles=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry353.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding49.geometry353.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding49.row353_checked
  exact realized_nine_core Erdos132.NineProjective.Page24.row353 Erdos132.IntegralProjection.Page16.model353 Erdos132.IntegralProjection.Page16.old353 Erdos132.IntegralAnchor.Page49.row353 Erdos132.NineQuartetCensus.Binding49.geometry353
    ⟨1,2,360⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page16.row353_consistent (by decide)
    Erdos132.NineProjective.Page24.row353_checked Erdos132.IntegralProjection.Page16.row353_checked
    align Erdos132.NineQuartetCensus.Page49.row353 Erdos132.NineQuartetCensus.Binding49.labels353 geometry counts Erdos132.NineQuartetCensus.Page49.row353_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row353_three

end Erdos132.NineQuartetCensus.Physical49
