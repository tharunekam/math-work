import NineCoreRealization
import NineLowerPage35
import NineQuartetPage35
import IntegralBindingPage11

namespace Erdos132.NineQuartetCensus.Physical35
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row259_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90410cb0c964945320a6b963448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row259.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower35.row259_checked
  have info : Erdos132.NineQuartetCensus.Binding35.geometry259.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry259.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry259.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding35.geometry259.circles=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry259.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry259.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding35.row259_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row259 Erdos132.IntegralProjection.Page11.model259 Erdos132.IntegralProjection.Page11.old259 Erdos132.IntegralAnchor.Page35.row259 Erdos132.NineQuartetCensus.Binding35.geometry259
    ⟨1,2,12⟩ ⟨1,2,12⟩ _ Erdos132.IntegralReference.Page11.row259_consistent (by decide)
    Erdos132.NineProjective.Page17.row259_checked Erdos132.IntegralProjection.Page11.row259_checked
    align Erdos132.NineQuartetCensus.Page35.row259 Erdos132.NineQuartetCensus.Binding35.labels259 geometry counts Erdos132.NineQuartetCensus.Page35.row259_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row259_three

theorem row260_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db29a6d360b45a00aa1c4c8088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row260.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower35.row260_checked
  have info : Erdos132.NineQuartetCensus.Binding35.geometry260.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry260.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry260.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding35.geometry260.circles=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry260.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry260.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding35.row260_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row260 Erdos132.IntegralProjection.Page11.model260 Erdos132.IntegralProjection.Page11.old260 Erdos132.IntegralAnchor.Page35.row260 Erdos132.NineQuartetCensus.Binding35.geometry260
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page11.row260_consistent (by decide)
    Erdos132.NineProjective.Page17.row260_checked Erdos132.IntegralProjection.Page11.row260_checked
    align Erdos132.NineQuartetCensus.Page35.row260 Erdos132.NineQuartetCensus.Binding35.labels260 geometry counts Erdos132.NineQuartetCensus.Page35.row260_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row260_three

theorem row261_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x11b9658d41180ab66815c4d8088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row261.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower35.row261_checked
  have info : Erdos132.NineQuartetCensus.Binding35.geometry261.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry261.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry261.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding35.geometry261.circles=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry261.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry261.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding35.row261_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row261 Erdos132.IntegralProjection.Page11.model261 Erdos132.IntegralProjection.Page11.old261 Erdos132.IntegralAnchor.Page35.row261 Erdos132.NineQuartetCensus.Binding35.geometry261
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page11.row261_consistent (by decide)
    Erdos132.NineProjective.Page17.row261_checked Erdos132.IntegralProjection.Page11.row261_checked
    align Erdos132.NineQuartetCensus.Page35.row261 Erdos132.NineQuartetCensus.Binding35.labels261 geometry counts Erdos132.NineQuartetCensus.Page35.row261_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row261_three

theorem row262_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa8da2d30aa09110a0d423281088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row262.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower35.row262_checked
  have info : Erdos132.NineQuartetCensus.Binding35.geometry262.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry262.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry262.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding35.geometry262.circles=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry262.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry262.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding35.row262_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row262 Erdos132.IntegralProjection.Page11.model262 Erdos132.IntegralProjection.Page11.old262 Erdos132.IntegralAnchor.Page35.row262 Erdos132.NineQuartetCensus.Binding35.geometry262
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page11.row262_consistent (by decide)
    Erdos132.NineProjective.Page17.row262_checked Erdos132.IntegralProjection.Page11.row262_checked
    align Erdos132.NineQuartetCensus.Page35.row262 Erdos132.NineQuartetCensus.Binding35.labels262 geometry counts Erdos132.NineQuartetCensus.Page35.row262_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row262_three

theorem row264_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb459458a54edb04025812691088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row264.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower35.row264_checked
  have info : Erdos132.NineQuartetCensus.Binding35.geometry264.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry264.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry264.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding35.geometry264.circles=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry264.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding35.geometry264.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding35.row264_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row264 Erdos132.IntegralProjection.Page11.model264 Erdos132.IntegralProjection.Page11.old264 Erdos132.IntegralAnchor.Page35.row264 Erdos132.NineQuartetCensus.Binding35.geometry264
    ⟨1,2,3150⟩ ⟨1,2,3150⟩ _ Erdos132.IntegralReference.Page11.row264_consistent (by decide)
    Erdos132.NineProjective.Page17.row264_checked Erdos132.IntegralProjection.Page11.row264_checked
    align Erdos132.NineQuartetCensus.Page35.row264 Erdos132.NineQuartetCensus.Binding35.labels264 geometry counts Erdos132.NineQuartetCensus.Page35.row264_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row264_three

end Erdos132.NineQuartetCensus.Physical35
