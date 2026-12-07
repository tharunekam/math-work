import NineCoreRealization
import NineLowerPage40
import NineQuartetPage40
import IntegralBindingPage13

namespace Erdos132.NineQuartetCensus.Physical40
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row292_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa481c8a201c74109a7636a3088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row292.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower40.row292_checked
  have info : Erdos132.NineQuartetCensus.Binding40.geometry292.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry292.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry292.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding40.geometry292.circles=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry292.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry292.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding40.row292_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row292 Erdos132.IntegralProjection.Page13.model292 Erdos132.IntegralProjection.Page13.old292 Erdos132.IntegralAnchor.Page40.row292 Erdos132.NineQuartetCensus.Binding40.geometry292
    ⟨1,2,6300⟩ ⟨1,2,6300⟩ _ Erdos132.IntegralReference.Page13.row292_consistent (by decide)
    Erdos132.NineProjective.Page20.row292_checked Erdos132.IntegralProjection.Page13.row292_checked
    align Erdos132.NineQuartetCensus.Page40.row292 Erdos132.NineQuartetCensus.Binding40.labels292 geometry counts Erdos132.NineQuartetCensus.Page40.row292_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row292_three

theorem row293_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x65b35bb6b70bb1912b80ab23088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row293.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower40.row293_checked
  have info : Erdos132.NineQuartetCensus.Binding40.geometry293.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry293.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry293.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding40.geometry293.circles=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry293.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry293.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding40.row293_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row293 Erdos132.IntegralProjection.Page13.model293 Erdos132.IntegralProjection.Page13.old293 Erdos132.IntegralAnchor.Page40.row293 Erdos132.NineQuartetCensus.Binding40.geometry293
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page13.row293_consistent (by decide)
    Erdos132.NineProjective.Page20.row293_checked Erdos132.IntegralProjection.Page13.row293_checked
    align Erdos132.NineQuartetCensus.Page40.row293 Erdos132.NineQuartetCensus.Binding40.labels293 geometry counts Erdos132.NineQuartetCensus.Page40.row293_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row293_three

theorem row294_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6da8db4626cb8a231a2a5363088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row294.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower40.row294_checked
  have info : Erdos132.NineQuartetCensus.Binding40.geometry294.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry294.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry294.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding40.geometry294.circles=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry294.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry294.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding40.row294_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row294 Erdos132.IntegralProjection.Page13.model294 Erdos132.IntegralProjection.Page13.old294 Erdos132.IntegralAnchor.Page40.row294 Erdos132.NineQuartetCensus.Binding40.geometry294
    ⟨1,2,17010⟩ ⟨1,2,17010⟩ _ Erdos132.IntegralReference.Page13.row294_consistent (by decide)
    Erdos132.NineProjective.Page20.row294_checked Erdos132.IntegralProjection.Page13.row294_checked
    align Erdos132.NineQuartetCensus.Page40.row294 Erdos132.NineQuartetCensus.Binding40.labels294 geometry counts Erdos132.NineQuartetCensus.Page40.row294_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row294_three

theorem row295_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db75d693b62ae552a81d563088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row295.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower40.row295_checked
  have info : Erdos132.NineQuartetCensus.Binding40.geometry295.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry295.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry295.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding40.geometry295.circles=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry295.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry295.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding40.row295_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row295 Erdos132.IntegralProjection.Page13.model295 Erdos132.IntegralProjection.Page13.old295 Erdos132.IntegralAnchor.Page40.row295 Erdos132.NineQuartetCensus.Binding40.geometry295
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page13.row295_consistent (by decide)
    Erdos132.NineProjective.Page20.row295_checked Erdos132.IntegralProjection.Page13.row295_checked
    align Erdos132.NineQuartetCensus.Page40.row295 Erdos132.NineQuartetCensus.Binding40.labels295 geometry counts Erdos132.NineQuartetCensus.Page40.row295_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row295_three

theorem row296_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24934d64bb4b36c0e9823963088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row296.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower40.row296_checked
  have info : Erdos132.NineQuartetCensus.Binding40.geometry296.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry296.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry296.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding40.geometry296.circles=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry296.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding40.geometry296.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding40.row296_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row296 Erdos132.IntegralProjection.Page13.model296 Erdos132.IntegralProjection.Page13.old296 Erdos132.IntegralAnchor.Page40.row296 Erdos132.NineQuartetCensus.Binding40.geometry296
    ⟨1,3,2430⟩ ⟨1,3,2430⟩ _ Erdos132.IntegralReference.Page13.row296_consistent (by decide)
    Erdos132.NineProjective.Page20.row296_checked Erdos132.IntegralProjection.Page13.row296_checked
    align Erdos132.NineQuartetCensus.Page40.row296 Erdos132.NineQuartetCensus.Binding40.labels296 geometry counts Erdos132.NineQuartetCensus.Page40.row296_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row296_three

end Erdos132.NineQuartetCensus.Physical40
