import NineCoreRealization
import NineLowerPage37
import NineQuartetPage37
import IntegralBindingPage12

namespace Erdos132.NineQuartetCensus.Physical37
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row273_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x251a4d3698a2b2b34c8ac91a088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row273.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower37.row273_checked
  have info : Erdos132.NineQuartetCensus.Binding37.geometry273.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry273.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry273.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding37.geometry273.circles=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry273.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry273.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding37.row273_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row273 Erdos132.IntegralProjection.Page12.model273 Erdos132.IntegralProjection.Page12.old273 Erdos132.IntegralAnchor.Page37.row273 Erdos132.NineQuartetCensus.Binding37.geometry273
    ⟨1,2,180⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page12.row273_consistent (by decide)
    Erdos132.NineProjective.Page18.row273_checked Erdos132.IntegralProjection.Page12.row273_checked
    align Erdos132.NineQuartetCensus.Page37.row273 Erdos132.NineQuartetCensus.Binding37.labels273 geometry counts Erdos132.NineQuartetCensus.Page37.row273_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row273_three

theorem row275_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8d272402d91d75aac30140c3088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row275.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower37.row275_checked
  have info : Erdos132.NineQuartetCensus.Binding37.geometry275.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry275.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry275.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding37.geometry275.circles=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry275.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry275.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding37.row275_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row275 Erdos132.IntegralProjection.Page12.model275 Erdos132.IntegralProjection.Page12.old275 Erdos132.IntegralAnchor.Page37.row275 Erdos132.NineQuartetCensus.Binding37.geometry275
    ⟨1,3,3780⟩ ⟨1,3,3780⟩ _ Erdos132.IntegralReference.Page12.row275_consistent (by decide)
    Erdos132.NineProjective.Page18.row275_checked Erdos132.IntegralProjection.Page12.row275_checked
    align Erdos132.NineQuartetCensus.Page37.row275 Erdos132.NineQuartetCensus.Binding37.labels275 geometry counts Erdos132.NineQuartetCensus.Page37.row275_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row275_three

theorem row276_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8d272402d91b0c055d6ac0c3088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row276.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower37.row276_checked
  have info : Erdos132.NineQuartetCensus.Binding37.geometry276.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry276.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry276.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding37.geometry276.circles=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry276.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry276.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding37.row276_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row276 Erdos132.IntegralProjection.Page12.model276 Erdos132.IntegralProjection.Page12.old276 Erdos132.IntegralAnchor.Page37.row276 Erdos132.NineQuartetCensus.Binding37.geometry276
    ⟨1,3,1584⟩ ⟨1,3,1584⟩ _ Erdos132.IntegralReference.Page12.row276_consistent (by decide)
    Erdos132.NineProjective.Page18.row276_checked Erdos132.IntegralProjection.Page12.row276_checked
    align Erdos132.NineQuartetCensus.Page37.row276 Erdos132.NineQuartetCensus.Binding37.labels276 geometry counts Erdos132.NineQuartetCensus.Page37.row276_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row276_three

theorem row277_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d66d75da0912b4cd01a303088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row277.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower37.row277_checked
  have info : Erdos132.NineQuartetCensus.Binding37.geometry277.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry277.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry277.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding37.geometry277.circles=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry277.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry277.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding37.row277_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row277 Erdos132.IntegralProjection.Page12.model277 Erdos132.IntegralProjection.Page12.old277 Erdos132.IntegralAnchor.Page37.row277 Erdos132.NineQuartetCensus.Binding37.geometry277
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page12.row277_consistent (by decide)
    Erdos132.NineProjective.Page18.row277_checked Erdos132.IntegralProjection.Page12.row277_checked
    align Erdos132.NineQuartetCensus.Page37.row277 Erdos132.NineQuartetCensus.Binding37.labels277 geometry counts Erdos132.NineQuartetCensus.Page37.row277_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row277_three

theorem row278_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x66392162316115a4d820c20b088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row278.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower37.row278_checked
  have info : Erdos132.NineQuartetCensus.Binding37.geometry278.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry278.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry278.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding37.geometry278.circles=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry278.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding37.geometry278.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding37.row278_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row278 Erdos132.IntegralProjection.Page12.model278 Erdos132.IntegralProjection.Page12.old278 Erdos132.IntegralAnchor.Page37.row278 Erdos132.NineQuartetCensus.Binding37.geometry278
    ⟨1,2,5040⟩ ⟨1,2,5040⟩ _ Erdos132.IntegralReference.Page12.row278_consistent (by decide)
    Erdos132.NineProjective.Page18.row278_checked Erdos132.IntegralProjection.Page12.row278_checked
    align Erdos132.NineQuartetCensus.Page37.row278 Erdos132.NineQuartetCensus.Binding37.labels278 geometry counts Erdos132.NineQuartetCensus.Page37.row278_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row278_three

end Erdos132.NineQuartetCensus.Physical37
