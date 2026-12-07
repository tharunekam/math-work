import NineCoreRealization
import NineLowerPage80
import NineQuartetPage80
import IntegralBindingPage26

namespace Erdos132.NineQuartetCensus.Physical80
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row552_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dd6dd45aa5a7598ab70aa8c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row552.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower80.row552_checked
  have info : Erdos132.NineQuartetCensus.Binding80.geometry552.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry552.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry552.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding80.geometry552.circles=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry552.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry552.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding80.row552_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row552 Erdos132.IntegralProjection.Page26.model552 Erdos132.IntegralProjection.Page26.old552 Erdos132.IntegralAnchor.Page80.row552 Erdos132.NineQuartetCensus.Binding80.geometry552
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page26.row552_consistent (by decide)
    Erdos132.NineProjective.Page40.row552_checked Erdos132.IntegralProjection.Page26.row552_checked
    align Erdos132.NineQuartetCensus.Page80.row552 Erdos132.NineQuartetCensus.Binding80.labels552 geometry counts Erdos132.NineQuartetCensus.Page80.row552_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row552_three

theorem row553_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49229528a562469a6549ca8c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row553.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower80.row553_checked
  have info : Erdos132.NineQuartetCensus.Binding80.geometry553.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry553.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry553.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding80.geometry553.circles=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry553.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry553.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding80.row553_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row553 Erdos132.IntegralProjection.Page26.model553 Erdos132.IntegralProjection.Page26.old553 Erdos132.IntegralAnchor.Page80.row553 Erdos132.NineQuartetCensus.Binding80.geometry553
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page26.row553_consistent (by decide)
    Erdos132.NineProjective.Page40.row553_checked Erdos132.IntegralProjection.Page26.row553_checked
    align Erdos132.NineQuartetCensus.Page80.row553 Erdos132.NineQuartetCensus.Binding80.labels553 geometry counts Erdos132.NineQuartetCensus.Page80.row553_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row553_three

theorem row554_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9244e35146c94688d4a4d4cc688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row554.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower80.row554_checked
  have info : Erdos132.NineQuartetCensus.Binding80.geometry554.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry554.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry554.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding80.geometry554.circles=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry554.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry554.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding80.row554_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row554 Erdos132.IntegralProjection.Page26.model554 Erdos132.IntegralProjection.Page26.old554 Erdos132.IntegralAnchor.Page80.row554 Erdos132.NineQuartetCensus.Binding80.geometry554
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page26.row554_consistent (by decide)
    Erdos132.NineProjective.Page40.row554_checked Erdos132.IntegralProjection.Page26.row554_checked
    align Erdos132.NineQuartetCensus.Page80.row554 Erdos132.NineQuartetCensus.Binding80.labels554 geometry counts Erdos132.NineQuartetCensus.Page80.row554_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row554_three

theorem row555_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90c1240e194c84d00c70a10c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row555.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower80.row555_checked
  have info : Erdos132.NineQuartetCensus.Binding80.geometry555.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry555.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry555.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding80.geometry555.circles=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry555.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry555.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding80.row555_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row555 Erdos132.IntegralProjection.Page26.model555 Erdos132.IntegralProjection.Page26.old555 Erdos132.IntegralAnchor.Page80.row555 Erdos132.NineQuartetCensus.Binding80.geometry555
    ⟨1,2,24⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page26.row555_consistent (by decide)
    Erdos132.NineProjective.Page40.row555_checked Erdos132.IntegralProjection.Page26.row555_checked
    align Erdos132.NineQuartetCensus.Page80.row555 Erdos132.NineQuartetCensus.Binding80.labels555 geometry counts Erdos132.NineQuartetCensus.Page80.row555_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row555_three

theorem row556_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x492a92a61b04a4440c70a10c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row556.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower80.row556_checked
  have info : Erdos132.NineQuartetCensus.Binding80.geometry556.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry556.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry556.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding80.geometry556.circles=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry556.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding80.geometry556.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding80.row556_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row556 Erdos132.IntegralProjection.Page26.model556 Erdos132.IntegralProjection.Page26.old556 Erdos132.IntegralAnchor.Page80.row556 Erdos132.NineQuartetCensus.Binding80.geometry556
    ⟨1,4,2430⟩ ⟨1,4,2430⟩ _ Erdos132.IntegralReference.Page26.row556_consistent (by decide)
    Erdos132.NineProjective.Page40.row556_checked Erdos132.IntegralProjection.Page26.row556_checked
    align Erdos132.NineQuartetCensus.Page80.row556 Erdos132.NineQuartetCensus.Binding80.labels556 geometry counts Erdos132.NineQuartetCensus.Page80.row556_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row556_three

end Erdos132.NineQuartetCensus.Physical80
