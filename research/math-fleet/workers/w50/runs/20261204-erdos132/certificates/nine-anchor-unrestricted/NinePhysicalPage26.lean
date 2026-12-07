import NineCoreRealization
import NineLowerPage26
import NineQuartetPage26
import IntegralBindingPage08

namespace Erdos132.NineQuartetCensus.Physical26
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row200_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da2894252c15332808c518448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row200.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower26.row200_checked
  have info : Erdos132.NineQuartetCensus.Binding26.geometry200.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry200.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry200.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding26.geometry200.circles=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry200.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry200.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding26.row200_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row200 Erdos132.IntegralProjection.Page08.model200 Erdos132.IntegralProjection.Page08.old200 Erdos132.IntegralAnchor.Page26.row200 Erdos132.NineQuartetCensus.Binding26.geometry200
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page08.row200_consistent (by decide)
    Erdos132.NineProjective.Page13.row200_checked Erdos132.IntegralProjection.Page08.row200_checked
    align Erdos132.NineQuartetCensus.Page26.row200 Erdos132.NineQuartetCensus.Binding26.labels200 geometry counts Erdos132.NineQuartetCensus.Page26.row200_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row200_three

theorem row201_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb5c25460365b09a2d064b441448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row201.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower26.row201_checked
  have info : Erdos132.NineQuartetCensus.Binding26.geometry201.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry201.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry201.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding26.geometry201.circles=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry201.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry201.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding26.row201_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row201 Erdos132.IntegralProjection.Page08.model201 Erdos132.IntegralProjection.Page08.old201 Erdos132.IntegralAnchor.Page26.row201 Erdos132.NineQuartetCensus.Binding26.geometry201
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page08.row201_consistent (by decide)
    Erdos132.NineProjective.Page13.row201_checked Erdos132.IntegralProjection.Page08.row201_checked
    align Erdos132.NineQuartetCensus.Page26.row201 Erdos132.NineQuartetCensus.Binding26.labels201 geometry counts Erdos132.NineQuartetCensus.Page26.row201_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row201_three

theorem row202_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x81b0da2d366b088819503081448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row202.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower26.row202_checked
  have info : Erdos132.NineQuartetCensus.Binding26.geometry202.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry202.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry202.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding26.geometry202.circles=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry202.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry202.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding26.row202_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row202 Erdos132.IntegralProjection.Page08.model202 Erdos132.IntegralProjection.Page08.old202 Erdos132.IntegralAnchor.Page26.row202 Erdos132.NineQuartetCensus.Binding26.geometry202
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page08.row202_consistent (by decide)
    Erdos132.NineProjective.Page13.row202_checked Erdos132.IntegralProjection.Page08.row202_checked
    align Erdos132.NineQuartetCensus.Page26.row202 Erdos132.NineQuartetCensus.Binding26.labels202 geometry counts Erdos132.NineQuartetCensus.Page26.row202_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row202_three

theorem row203_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0xc38046c31042e02628c1448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row203.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower26.row203_checked
  have info : Erdos132.NineQuartetCensus.Binding26.geometry203.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry203.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry203.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding26.geometry203.circles=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry203.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry203.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding26.row203_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row203 Erdos132.IntegralProjection.Page08.model203 Erdos132.IntegralProjection.Page08.old203 Erdos132.IntegralAnchor.Page26.row203 Erdos132.NineQuartetCensus.Binding26.geometry203
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page08.row203_consistent (by decide)
    Erdos132.NineProjective.Page13.row203_checked Erdos132.IntegralProjection.Page08.row203_checked
    align Erdos132.NineQuartetCensus.Page26.row203 Erdos132.NineQuartetCensus.Binding26.labels203 geometry counts Erdos132.NineQuartetCensus.Page26.row203_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row203_three

theorem row204_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92500510000328b25a64a689448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row204.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower26.row204_checked
  have info : Erdos132.NineQuartetCensus.Binding26.geometry204.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry204.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry204.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding26.geometry204.circles=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry204.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding26.geometry204.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding26.row204_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row204 Erdos132.IntegralProjection.Page08.model204 Erdos132.IntegralProjection.Page08.old204 Erdos132.IntegralAnchor.Page26.row204 Erdos132.NineQuartetCensus.Binding26.geometry204
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page08.row204_consistent (by decide)
    Erdos132.NineProjective.Page13.row204_checked Erdos132.IntegralProjection.Page08.row204_checked
    align Erdos132.NineQuartetCensus.Page26.row204 Erdos132.NineQuartetCensus.Binding26.labels204 geometry counts Erdos132.NineQuartetCensus.Page26.row204_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row204_three

end Erdos132.NineQuartetCensus.Physical26
