import NineCoreRealization
import NineLowerPage12
import NineQuartetPage12
import IntegralBindingPage04

namespace Erdos132.NineQuartetCensus.Physical12
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row107_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x2412c921c09045321a29409b440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row107.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower12.row107_checked
  have info : Erdos132.NineQuartetCensus.Binding12.geometry107.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry107.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry107.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding12.geometry107.circles=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry107.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry107.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding12.row107_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row107 Erdos132.IntegralProjection.Page04.model107 Erdos132.IntegralProjection.Page04.old107 Erdos132.IntegralAnchor.Page12.row107 Erdos132.NineQuartetCensus.Binding12.geometry107
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page04.row107_consistent (by decide)
    Erdos132.NineProjective.Page06.row107_checked Erdos132.IntegralProjection.Page04.row107_checked
    align Erdos132.NineQuartetCensus.Page12.row107 Erdos132.NineQuartetCensus.Binding12.labels107 geometry counts Erdos132.NineQuartetCensus.Page12.row107_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row107_three

theorem row108_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x20005100b2165164a2d029b440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row108.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower12.row108_checked
  have info : Erdos132.NineQuartetCensus.Binding12.geometry108.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry108.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry108.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding12.geometry108.circles=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry108.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry108.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding12.row108_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row108 Erdos132.IntegralProjection.Page04.model108 Erdos132.IntegralProjection.Page04.old108 Erdos132.IntegralAnchor.Page12.row108 Erdos132.NineQuartetCensus.Binding12.geometry108
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page04.row108_consistent (by decide)
    Erdos132.NineProjective.Page06.row108_checked Erdos132.IntegralProjection.Page04.row108_checked
    align Erdos132.NineQuartetCensus.Page12.row108 Erdos132.NineQuartetCensus.Binding12.labels108 geometry counts Erdos132.NineQuartetCensus.Page12.row108_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row108_three

theorem row112_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb55428492702883098501423440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row112.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower12.row112_checked
  have info : Erdos132.NineQuartetCensus.Binding12.geometry112.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry112.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry112.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding12.geometry112.circles=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry112.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry112.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding12.row112_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row112 Erdos132.IntegralProjection.Page04.model112 Erdos132.IntegralProjection.Page04.old112 Erdos132.IntegralAnchor.Page12.row112 Erdos132.NineQuartetCensus.Binding12.geometry112
    ⟨1,2,1008⟩ ⟨1,2,2016⟩ _ Erdos132.IntegralReference.Page04.row112_consistent (by decide)
    Erdos132.NineProjective.Page06.row112_checked Erdos132.IntegralProjection.Page04.row112_checked
    align Erdos132.NineQuartetCensus.Page12.row112 Erdos132.NineQuartetCensus.Binding12.labels112 geometry counts Erdos132.NineQuartetCensus.Page12.row112_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row112_three

theorem row115_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49245424c4e444d70b4c42e3440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row115.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower12.row115_checked
  have info : Erdos132.NineQuartetCensus.Binding12.geometry115.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry115.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry115.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding12.geometry115.circles=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry115.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry115.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding12.row115_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row115 Erdos132.IntegralProjection.Page04.model115 Erdos132.IntegralProjection.Page04.old115 Erdos132.IntegralAnchor.Page12.row115 Erdos132.NineQuartetCensus.Binding12.geometry115
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page04.row115_consistent (by decide)
    Erdos132.NineProjective.Page06.row115_checked Erdos132.IntegralProjection.Page04.row115_checked
    align Erdos132.NineQuartetCensus.Page12.row115 Erdos132.NineQuartetCensus.Binding12.labels115 geometry counts Erdos132.NineQuartetCensus.Page12.row115_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row115_three

theorem row116_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4ab49c49551b51349466c6e3440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page06.row116.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower12.row116_checked
  have info : Erdos132.NineQuartetCensus.Binding12.geometry116.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry116.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry116.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding12.geometry116.circles=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry116.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding12.geometry116.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding12.row116_checked
  exact realized_nine_core Erdos132.NineProjective.Page06.row116 Erdos132.IntegralProjection.Page04.model116 Erdos132.IntegralProjection.Page04.old116 Erdos132.IntegralAnchor.Page12.row116 Erdos132.NineQuartetCensus.Binding12.geometry116
    ⟨1,2,96⟩ ⟨1,2,96⟩ _ Erdos132.IntegralReference.Page04.row116_consistent (by decide)
    Erdos132.NineProjective.Page06.row116_checked Erdos132.IntegralProjection.Page04.row116_checked
    align Erdos132.NineQuartetCensus.Page12.row116 Erdos132.NineQuartetCensus.Binding12.labels116 geometry counts Erdos132.NineQuartetCensus.Page12.row116_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row116_three

end Erdos132.NineQuartetCensus.Physical12
