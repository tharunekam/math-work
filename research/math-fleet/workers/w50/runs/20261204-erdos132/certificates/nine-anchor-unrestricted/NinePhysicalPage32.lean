import NineCoreRealization
import NineLowerPage32
import NineQuartetPage32
import IntegralBindingPage10

namespace Erdos132.NineQuartetCensus.Physical32
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row238_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb45b6d4056a856b21d4e00d3448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row238.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower32.row238_checked
  have info : Erdos132.NineQuartetCensus.Binding32.geometry238.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry238.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry238.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding32.geometry238.circles=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry238.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry238.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding32.row238_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row238 Erdos132.IntegralProjection.Page10.model238 Erdos132.IntegralProjection.Page10.old238 Erdos132.IntegralAnchor.Page32.row238 Erdos132.NineQuartetCensus.Binding32.geometry238
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page10.row238_consistent (by decide)
    Erdos132.NineProjective.Page16.row238_checked Erdos132.IntegralProjection.Page10.row238_checked
    align Erdos132.NineQuartetCensus.Page32.row238 Erdos132.NineQuartetCensus.Binding32.labels238 geometry counts Erdos132.NineQuartetCensus.Page32.row238_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row238_three

theorem row240_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92486150b6a151baa12c32d3448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row240.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower32.row240_checked
  have info : Erdos132.NineQuartetCensus.Binding32.geometry240.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry240.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry240.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding32.geometry240.circles=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry240.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry240.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding32.row240_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row240 Erdos132.IntegralProjection.Page10.model240 Erdos132.IntegralProjection.Page10.old240 Erdos132.IntegralAnchor.Page32.row240 Erdos132.NineQuartetCensus.Binding32.geometry240
    ⟨1,2,3150⟩ ⟨1,2,3150⟩ _ Erdos132.IntegralReference.Page10.row240_consistent (by decide)
    Erdos132.NineProjective.Page16.row240_checked Erdos132.IntegralProjection.Page10.row240_checked
    align Erdos132.NineQuartetCensus.Page32.row240 Erdos132.NineQuartetCensus.Binding32.labels240 geometry counts Erdos132.NineQuartetCensus.Page32.row240_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row240_three

theorem row241_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6cbb1ca6b25d2d95134c98d3448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row241.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower32.row241_checked
  have info : Erdos132.NineQuartetCensus.Binding32.geometry241.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry241.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry241.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding32.geometry241.circles=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry241.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry241.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding32.row241_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row241 Erdos132.IntegralProjection.Page10.model241 Erdos132.IntegralProjection.Page10.old241 Erdos132.IntegralAnchor.Page32.row241 Erdos132.NineQuartetCensus.Binding32.geometry241
    ⟨1,2,180⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page10.row241_consistent (by decide)
    Erdos132.NineProjective.Page16.row241_checked Erdos132.IntegralProjection.Page10.row241_checked
    align Erdos132.NineQuartetCensus.Page32.row241 Erdos132.NineQuartetCensus.Binding32.labels241 geometry counts Erdos132.NineQuartetCensus.Page32.row241_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row241_three

theorem row243_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dba5b259adb2dd25b555b13448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row243.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower32.row243_checked
  have info : Erdos132.NineQuartetCensus.Binding32.geometry243.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry243.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry243.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding32.geometry243.circles=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry243.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry243.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding32.row243_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row243 Erdos132.IntegralProjection.Page10.model243 Erdos132.IntegralProjection.Page10.old243 Erdos132.IntegralAnchor.Page32.row243 Erdos132.NineQuartetCensus.Binding32.geometry243
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page10.row243_consistent (by decide)
    Erdos132.NineProjective.Page16.row243_checked Erdos132.IntegralProjection.Page10.row243_checked
    align Erdos132.NineQuartetCensus.Page32.row243 Erdos132.NineQuartetCensus.Binding32.labels243 geometry counts Erdos132.NineQuartetCensus.Page32.row243_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row243_three

theorem row244_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da95a2a15d5404c294b81b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row244.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower32.row244_checked
  have info : Erdos132.NineQuartetCensus.Binding32.geometry244.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry244.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry244.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding32.geometry244.circles=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry244.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding32.geometry244.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding32.row244_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row244 Erdos132.IntegralProjection.Page10.model244 Erdos132.IntegralProjection.Page10.old244 Erdos132.IntegralAnchor.Page32.row244 Erdos132.NineQuartetCensus.Binding32.geometry244
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page10.row244_consistent (by decide)
    Erdos132.NineProjective.Page16.row244_checked Erdos132.IntegralProjection.Page10.row244_checked
    align Erdos132.NineQuartetCensus.Page32.row244 Erdos132.NineQuartetCensus.Binding32.labels244 geometry counts Erdos132.NineQuartetCensus.Page32.row244_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row244_three

end Erdos132.NineQuartetCensus.Physical32
