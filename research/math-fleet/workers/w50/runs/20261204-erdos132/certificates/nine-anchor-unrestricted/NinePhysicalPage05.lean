import NineCoreRealization
import NineLowerPage05
import NineQuartetPage05
import IntegralBindingPage01

namespace Erdos132.NineQuartetCensus.Physical05
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row50_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x64935944b45325385951a6da240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row50.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower05.row50_checked
  have info : Erdos132.NineQuartetCensus.Binding05.geometry50.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry50.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry50.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding05.geometry50.circles=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry50.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry50.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding05.row50_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row50 Erdos132.IntegralProjection.Page01.model50 Erdos132.IntegralProjection.Page01.old50 Erdos132.IntegralAnchor.Page05.row50 Erdos132.NineQuartetCensus.Binding05.geometry50
    ⟨1,2,96⟩ ⟨1,2,96⟩ _ Erdos132.IntegralReference.Page01.row50_consistent (by decide)
    Erdos132.NineProjective.Page02.row50_checked Erdos132.IntegralProjection.Page01.row50_checked
    align Erdos132.NineQuartetCensus.Page05.row50 Erdos132.NineQuartetCensus.Binding05.labels50 geometry counts Erdos132.NineQuartetCensus.Page05.row50_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row50_three

theorem row53_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x485012ad54c0a93a155588da240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row53.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower05.row53_checked
  have info : Erdos132.NineQuartetCensus.Binding05.geometry53.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry53.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry53.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding05.geometry53.circles=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry53.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry53.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding05.row53_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row53 Erdos132.IntegralProjection.Page01.model53 Erdos132.IntegralProjection.Page01.old53 Erdos132.IntegralAnchor.Page05.row53 Erdos132.NineQuartetCensus.Binding05.geometry53
    ⟨1,2,630⟩ ⟨1,2,630⟩ _ Erdos132.IntegralReference.Page01.row53_consistent (by decide)
    Erdos132.NineProjective.Page02.row53_checked Erdos132.IntegralProjection.Page01.row53_checked
    align Erdos132.NineQuartetCensus.Page05.row53 Erdos132.NineQuartetCensus.Binding05.labels53 geometry counts Erdos132.NineQuartetCensus.Page05.row53_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row53_three

theorem row54_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db018add0e50c335805a8da240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row54.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower05.row54_checked
  have info : Erdos132.NineQuartetCensus.Binding05.geometry54.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry54.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry54.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding05.geometry54.circles=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry54.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry54.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding05.row54_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row54 Erdos132.IntegralProjection.Page01.model54 Erdos132.IntegralProjection.Page01.old54 Erdos132.IntegralAnchor.Page05.row54 Erdos132.NineQuartetCensus.Binding05.geometry54
    ⟨1,2,3432⟩ ⟨1,2,3432⟩ _ Erdos132.IntegralReference.Page01.row54_consistent (by decide)
    Erdos132.NineProjective.Page02.row54_checked Erdos132.IntegralProjection.Page01.row54_checked
    align Erdos132.NineQuartetCensus.Page05.row54 Erdos132.NineQuartetCensus.Binding05.labels54 geometry counts Erdos132.NineQuartetCensus.Page05.row54_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row54_three

theorem row55_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x25b264261861864a4c9648da240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row55.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower05.row55_checked
  have info : Erdos132.NineQuartetCensus.Binding05.geometry55.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry55.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry55.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding05.geometry55.circles=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry55.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry55.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding05.row55_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row55 Erdos132.IntegralProjection.Page01.model55 Erdos132.IntegralProjection.Page01.old55 Erdos132.IntegralAnchor.Page05.row55 Erdos132.NineQuartetCensus.Binding05.geometry55
    ⟨1,2,4056⟩ ⟨1,2,4056⟩ _ Erdos132.IntegralReference.Page01.row55_consistent (by decide)
    Erdos132.NineProjective.Page02.row55_checked Erdos132.IntegralProjection.Page01.row55_checked
    align Erdos132.NineQuartetCensus.Page05.row55 Erdos132.NineQuartetCensus.Binding05.labels55 geometry counts Erdos132.NineQuartetCensus.Page05.row55_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row55_three

theorem row56_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49ba9555aacd44c4952eb31a240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page02.row56.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower05.row56_checked
  have info : Erdos132.NineQuartetCensus.Binding05.geometry56.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry56.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry56.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding05.geometry56.circles=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry56.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding05.geometry56.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding05.row56_checked
  exact realized_nine_core Erdos132.NineProjective.Page02.row56 Erdos132.IntegralProjection.Page01.model56 Erdos132.IntegralProjection.Page01.old56 Erdos132.IntegralAnchor.Page05.row56 Erdos132.NineQuartetCensus.Binding05.geometry56
    ⟨1,2,8820⟩ ⟨1,2,8820⟩ _ Erdos132.IntegralReference.Page01.row56_consistent (by decide)
    Erdos132.NineProjective.Page02.row56_checked Erdos132.IntegralProjection.Page01.row56_checked
    align Erdos132.NineQuartetCensus.Page05.row56 Erdos132.NineQuartetCensus.Binding05.labels56 geometry counts Erdos132.NineQuartetCensus.Page05.row56_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row56_three

end Erdos132.NineQuartetCensus.Physical05
