import NineCoreRealization
import NineLowerPage11
import NineQuartetPage11
import IntegralBindingPage03

namespace Erdos132.NineQuartetCensus.Physical11
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row100_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24a62806a02d893a138910d3440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row100.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower11.row100_checked
  have info : Erdos132.NineQuartetCensus.Binding11.geometry100.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry100.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry100.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding11.geometry100.circles=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry100.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry100.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding11.row100_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row100 Erdos132.IntegralProjection.Page03.model100 Erdos132.IntegralProjection.Page03.old100 Erdos132.IntegralAnchor.Page11.row100 Erdos132.NineQuartetCensus.Binding11.geometry100
    ⟨1,3,180⟩ ⟨1,3,180⟩ _ Erdos132.IntegralReference.Page03.row100_consistent (by decide)
    Erdos132.NineProjective.Page05.row100_checked Erdos132.IntegralProjection.Page03.row100_checked
    align Erdos132.NineQuartetCensus.Page11.row100 Erdos132.NineQuartetCensus.Binding11.labels100 geometry counts Erdos132.NineQuartetCensus.Page11.row100_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row100_three

theorem row101_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d628b45a98ad2012ae10d3440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row101.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower11.row101_checked
  have info : Erdos132.NineQuartetCensus.Binding11.geometry101.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry101.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry101.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding11.geometry101.circles=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry101.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry101.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding11.row101_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row101 Erdos132.IntegralProjection.Page03.model101 Erdos132.IntegralProjection.Page03.old101 Erdos132.IntegralAnchor.Page11.row101 Erdos132.NineQuartetCensus.Binding11.geometry101
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page03.row101_consistent (by decide)
    Erdos132.NineProjective.Page05.row101_checked Erdos132.IntegralProjection.Page03.row101_checked
    align Erdos132.NineQuartetCensus.Page11.row101 Erdos132.NineQuartetCensus.Binding11.labels101 geometry counts Erdos132.NineQuartetCensus.Page11.row101_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row101_three

theorem row104_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dc65b24b6e33134cb521b13440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row104.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower11.row104_checked
  have info : Erdos132.NineQuartetCensus.Binding11.geometry104.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry104.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry104.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding11.geometry104.circles=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry104.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry104.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding11.row104_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row104 Erdos132.IntegralProjection.Page03.model104 Erdos132.IntegralProjection.Page03.old104 Erdos132.IntegralAnchor.Page11.row104 Erdos132.NineQuartetCensus.Binding11.geometry104
    ⟨1,2,4410⟩ ⟨1,2,4410⟩ _ Erdos132.IntegralReference.Page03.row104_consistent (by decide)
    Erdos132.NineProjective.Page05.row104_checked Erdos132.IntegralProjection.Page03.row104_checked
    align Erdos132.NineQuartetCensus.Page11.row104 Erdos132.NineQuartetCensus.Binding11.labels104 geometry counts Erdos132.NineQuartetCensus.Page11.row104_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row104_three

theorem row105_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x924aa449594974888d855b13440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row105.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower11.row105_checked
  have info : Erdos132.NineQuartetCensus.Binding11.geometry105.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry105.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry105.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding11.geometry105.circles=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry105.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry105.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding11.row105_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row105 Erdos132.IntegralProjection.Page03.model105 Erdos132.IntegralProjection.Page03.old105 Erdos132.IntegralAnchor.Page11.row105 Erdos132.NineQuartetCensus.Binding11.geometry105
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page03.row105_consistent (by decide)
    Erdos132.NineProjective.Page05.row105_checked Erdos132.IntegralProjection.Page03.row105_checked
    align Erdos132.NineQuartetCensus.Page11.row105 Erdos132.NineQuartetCensus.Binding11.labels105 geometry counts Erdos132.NineQuartetCensus.Page11.row105_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row105_three

theorem row106_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x3512d121da806504404e241b440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page05.row106.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower11.row106_checked
  have info : Erdos132.NineQuartetCensus.Binding11.geometry106.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry106.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry106.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding11.geometry106.circles=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry106.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding11.geometry106.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding11.row106_checked
  exact realized_nine_core Erdos132.NineProjective.Page05.row106 Erdos132.IntegralProjection.Page03.model106 Erdos132.IntegralProjection.Page03.old106 Erdos132.IntegralAnchor.Page11.row106 Erdos132.NineQuartetCensus.Binding11.geometry106
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page03.row106_consistent (by decide)
    Erdos132.NineProjective.Page05.row106_checked Erdos132.IntegralProjection.Page03.row106_checked
    align Erdos132.NineQuartetCensus.Page11.row106 Erdos132.NineQuartetCensus.Binding11.labels106 geometry counts Erdos132.NineQuartetCensus.Page11.row106_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row106_three

end Erdos132.NineQuartetCensus.Physical11
