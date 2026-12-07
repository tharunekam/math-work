import NineCoreRealization
import NineLowerPage43
import NineQuartetPage43
import IntegralBindingPage14

namespace Erdos132.NineQuartetCensus.Physical43
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row308_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92c52444a88188220b28a0ca288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row308.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower43.row308_checked
  have info : Erdos132.NineQuartetCensus.Binding43.geometry308.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry308.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry308.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding43.geometry308.circles=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry308.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry308.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding43.row308_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row308 Erdos132.IntegralProjection.Page14.model308 Erdos132.IntegralProjection.Page14.old308 Erdos132.IntegralAnchor.Page43.row308 Erdos132.NineQuartetCensus.Binding43.geometry308
    ⟨1,2,180⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page14.row308_consistent (by decide)
    Erdos132.NineProjective.Page21.row308_checked Erdos132.IntegralProjection.Page14.row308_checked
    align Erdos132.NineQuartetCensus.Page43.row308 Erdos132.NineQuartetCensus.Binding43.labels308 geometry counts Erdos132.NineQuartetCensus.Page43.row308_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row308_three

theorem row310_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6aa2aad5a854026c4a5b81a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row310.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower43.row310_checked
  have info : Erdos132.NineQuartetCensus.Binding43.geometry310.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry310.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry310.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding43.geometry310.circles=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry310.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry310.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding43.row310_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row310 Erdos132.IntegralProjection.Page14.model310 Erdos132.IntegralProjection.Page14.old310 Erdos132.IntegralAnchor.Page43.row310 Erdos132.NineQuartetCensus.Binding43.geometry310
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page14.row310_consistent (by decide)
    Erdos132.NineProjective.Page21.row310_checked Erdos132.IntegralProjection.Page14.row310_checked
    align Erdos132.NineQuartetCensus.Page43.row310 Erdos132.NineQuartetCensus.Binding43.labels310 geometry counts Erdos132.NineQuartetCensus.Page43.row310_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row310_three

theorem row311_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x1132110008980d9a9c8a125a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row311.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower43.row311_checked
  have info : Erdos132.NineQuartetCensus.Binding43.geometry311.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry311.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry311.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding43.geometry311.circles=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry311.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry311.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding43.row311_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row311 Erdos132.IntegralProjection.Page14.model311 Erdos132.IntegralProjection.Page14.old311 Erdos132.IntegralAnchor.Page43.row311 Erdos132.NineQuartetCensus.Binding43.geometry311
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page14.row311_consistent (by decide)
    Erdos132.NineProjective.Page21.row311_checked Erdos132.IntegralProjection.Page14.row311_checked
    align Erdos132.NineQuartetCensus.Page43.row311 Erdos132.NineQuartetCensus.Binding43.labels311 geometry counts Erdos132.NineQuartetCensus.Page43.row311_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row311_three

theorem row312_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6daaab2c4aab2931528985a288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row312.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower43.row312_checked
  have info : Erdos132.NineQuartetCensus.Binding43.geometry312.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry312.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry312.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding43.geometry312.circles=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry312.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry312.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding43.row312_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row312 Erdos132.IntegralProjection.Page14.model312 Erdos132.IntegralProjection.Page14.old312 Erdos132.IntegralAnchor.Page43.row312 Erdos132.NineQuartetCensus.Binding43.geometry312
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page14.row312_consistent (by decide)
    Erdos132.NineProjective.Page21.row312_checked Erdos132.IntegralProjection.Page14.row312_checked
    align Erdos132.NineQuartetCensus.Page43.row312 Erdos132.NineQuartetCensus.Binding43.labels312 geometry counts Erdos132.NineQuartetCensus.Page43.row312_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row312_three

theorem row313_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9a21b0002d80a1b0b2944da288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row313.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower43.row313_checked
  have info : Erdos132.NineQuartetCensus.Binding43.geometry313.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry313.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry313.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding43.geometry313.circles=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry313.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding43.geometry313.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding43.row313_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row313 Erdos132.IntegralProjection.Page14.model313 Erdos132.IntegralProjection.Page14.old313 Erdos132.IntegralAnchor.Page43.row313 Erdos132.NineQuartetCensus.Binding43.geometry313
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page14.row313_consistent (by decide)
    Erdos132.NineProjective.Page21.row313_checked Erdos132.IntegralProjection.Page14.row313_checked
    align Erdos132.NineQuartetCensus.Page43.row313 Erdos132.NineQuartetCensus.Binding43.labels313 geometry counts Erdos132.NineQuartetCensus.Page43.row313_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row313_three

end Erdos132.NineQuartetCensus.Physical43
