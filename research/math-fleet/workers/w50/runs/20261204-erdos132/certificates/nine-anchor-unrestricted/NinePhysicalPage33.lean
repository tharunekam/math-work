import NineCoreRealization
import NineLowerPage33
import NineQuartetPage33
import IntegralBindingPage11

namespace Erdos132.NineQuartetCensus.Physical33
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row245_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9218dc3218932a3b5a30285b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row245.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower33.row245_checked
  have info : Erdos132.NineQuartetCensus.Binding33.geometry245.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry245.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry245.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding33.geometry245.circles=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry245.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry245.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding33.row245_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row245 Erdos132.IntegralProjection.Page11.model245 Erdos132.IntegralProjection.Page11.old245 Erdos132.IntegralAnchor.Page33.row245 Erdos132.NineQuartetCensus.Binding33.geometry245
    ⟨1,2,3150⟩ ⟨1,2,3150⟩ _ Erdos132.IntegralReference.Page11.row245_consistent (by decide)
    Erdos132.NineProjective.Page16.row245_checked Erdos132.IntegralProjection.Page11.row245_checked
    align Erdos132.NineQuartetCensus.Page33.row245 Erdos132.NineQuartetCensus.Binding33.labels245 geometry counts Erdos132.NineQuartetCensus.Page33.row245_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row245_three

theorem row247_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x4a22923148924a431a4c989b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row247.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower33.row247_checked
  have info : Erdos132.NineQuartetCensus.Binding33.geometry247.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry247.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry247.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding33.geometry247.circles=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry247.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry247.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding33.row247_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row247 Erdos132.IntegralProjection.Page11.model247 Erdos132.IntegralProjection.Page11.old247 Erdos132.IntegralAnchor.Page33.row247 Erdos132.NineQuartetCensus.Binding33.geometry247
    ⟨1,2,72⟩ ⟨1,2,72⟩ _ Erdos132.IntegralReference.Page11.row247_consistent (by decide)
    Erdos132.NineProjective.Page16.row247_checked Erdos132.IntegralProjection.Page11.row247_checked
    align Erdos132.NineQuartetCensus.Page33.row247 Erdos132.NineQuartetCensus.Binding33.labels247 geometry counts Erdos132.NineQuartetCensus.Page33.row247_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row247_three

theorem row248_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x80801066050042b32225451b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row248.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower33.row248_checked
  have info : Erdos132.NineQuartetCensus.Binding33.geometry248.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry248.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry248.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding33.geometry248.circles=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry248.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry248.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding33.row248_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row248 Erdos132.IntegralProjection.Page11.model248 Erdos132.IntegralProjection.Page11.old248 Erdos132.IntegralAnchor.Page33.row248 Erdos132.NineQuartetCensus.Binding33.geometry248
    ⟨1,2,8160⟩ ⟨1,2,8160⟩ _ Erdos132.IntegralReference.Page11.row248_consistent (by decide)
    Erdos132.NineProjective.Page16.row248_checked Erdos132.IntegralProjection.Page11.row248_checked
    align Erdos132.NineQuartetCensus.Page33.row248 Erdos132.NineQuartetCensus.Binding33.labels248 geometry counts Erdos132.NineQuartetCensus.Page33.row248_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row248_three

theorem row250_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49449295456b9532ec45ab1b448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row250.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower33.row250_checked
  have info : Erdos132.NineQuartetCensus.Binding33.geometry250.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry250.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry250.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding33.geometry250.circles=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry250.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry250.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding33.row250_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row250 Erdos132.IntegralProjection.Page11.model250 Erdos132.IntegralProjection.Page11.old250 Erdos132.IntegralAnchor.Page33.row250 Erdos132.NineQuartetCensus.Binding33.geometry250
    ⟨1,2,270⟩ ⟨1,2,270⟩ _ Erdos132.IntegralReference.Page11.row250_consistent (by decide)
    Erdos132.NineProjective.Page16.row250_checked Erdos132.IntegralProjection.Page11.row250_checked
    align Erdos132.NineQuartetCensus.Page33.row250 Erdos132.NineQuartetCensus.Binding33.labels250 geometry counts Erdos132.NineQuartetCensus.Page33.row250_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row250_three

theorem row251_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d4ed56aa9ab43680adc023448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page16.row251.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower33.row251_checked
  have info : Erdos132.NineQuartetCensus.Binding33.geometry251.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry251.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry251.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding33.geometry251.circles=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry251.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding33.geometry251.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding33.row251_checked
  exact realized_nine_core Erdos132.NineProjective.Page16.row251 Erdos132.IntegralProjection.Page11.model251 Erdos132.IntegralProjection.Page11.old251 Erdos132.IntegralAnchor.Page33.row251 Erdos132.NineQuartetCensus.Binding33.geometry251
    ⟨1,2,900⟩ ⟨1,2,900⟩ _ Erdos132.IntegralReference.Page11.row251_consistent (by decide)
    Erdos132.NineProjective.Page16.row251_checked Erdos132.IntegralProjection.Page11.row251_checked
    align Erdos132.NineQuartetCensus.Page33.row251 Erdos132.NineQuartetCensus.Binding33.labels251 geometry counts Erdos132.NineQuartetCensus.Page33.row251_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row251_three

end Erdos132.NineQuartetCensus.Physical33
