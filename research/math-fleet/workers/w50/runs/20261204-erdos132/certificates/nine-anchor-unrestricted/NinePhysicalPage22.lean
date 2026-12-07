import NineCoreRealization
import NineLowerPage22
import NineQuartetPage22
import IntegralBindingPage07

namespace Erdos132.NineQuartetCensus.Physical22
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row174_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d32db34b1110d450901b290048 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row174.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower22.row174_checked
  have info : Erdos132.NineQuartetCensus.Binding22.geometry174.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry174.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry174.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding22.geometry174.circles=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry174.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry174.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding22.row174_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row174 Erdos132.IntegralProjection.Page07.model174 Erdos132.IntegralProjection.Page07.old174 Erdos132.IntegralAnchor.Page22.row174 Erdos132.NineQuartetCensus.Binding22.geometry174
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page07.row174_consistent (by decide)
    Erdos132.NineProjective.Page11.row174_checked Erdos132.IntegralProjection.Page07.row174_checked
    align Erdos132.NineQuartetCensus.Page22.row174 Erdos132.NineQuartetCensus.Binding22.labels174 geometry counts Erdos132.NineQuartetCensus.Page22.row174_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row174_three

theorem row175_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49a0920122ea2ab25b4a4690048 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row175.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower22.row175_checked
  have info : Erdos132.NineQuartetCensus.Binding22.geometry175.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry175.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry175.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding22.geometry175.circles=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry175.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry175.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding22.row175_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row175 Erdos132.IntegralProjection.Page07.model175 Erdos132.IntegralProjection.Page07.old175 Erdos132.IntegralAnchor.Page22.row175 Erdos132.NineQuartetCensus.Binding22.geometry175
    ⟨1,2,234⟩ ⟨1,2,234⟩ _ Erdos132.IntegralReference.Page07.row175_consistent (by decide)
    Erdos132.NineProjective.Page11.row175_checked Erdos132.IntegralProjection.Page07.row175_checked
    align Erdos132.NineQuartetCensus.Page22.row175 Erdos132.NineQuartetCensus.Binding22.labels175 geometry counts Erdos132.NineQuartetCensus.Page22.row175_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row175_three

theorem row176_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6c04558c460900b4646122d1048 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row176.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower22.row176_checked
  have info : Erdos132.NineQuartetCensus.Binding22.geometry176.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry176.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry176.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding22.geometry176.circles=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry176.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry176.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding22.row176_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row176 Erdos132.IntegralProjection.Page07.model176 Erdos132.IntegralProjection.Page07.old176 Erdos132.IntegralAnchor.Page22.row176 Erdos132.NineQuartetCensus.Binding22.geometry176
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page07.row176_consistent (by decide)
    Erdos132.NineProjective.Page11.row176_checked Erdos132.IntegralProjection.Page07.row176_checked
    align Erdos132.NineQuartetCensus.Page22.row176 Erdos132.NineQuartetCensus.Binding22.labels176 geometry counts Erdos132.NineQuartetCensus.Page22.row176_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row176_three

theorem row177_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x75baaaac261201b22b21c6d2048 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row177.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower22.row177_checked
  have info : Erdos132.NineQuartetCensus.Binding22.geometry177.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry177.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry177.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding22.geometry177.circles=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry177.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry177.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding22.row177_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row177 Erdos132.IntegralProjection.Page07.model177 Erdos132.IntegralProjection.Page07.old177 Erdos132.IntegralAnchor.Page22.row177 Erdos132.NineQuartetCensus.Binding22.geometry177
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page07.row177_consistent (by decide)
    Erdos132.NineProjective.Page11.row177_checked Erdos132.IntegralProjection.Page07.row177_checked
    align Erdos132.NineQuartetCensus.Page22.row177 Erdos132.NineQuartetCensus.Binding22.labels177 geometry counts Erdos132.NineQuartetCensus.Page22.row177_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row177_three

theorem row182_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6814c26d005545028aa5c6d0248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row182.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower22.row182_checked
  have info : Erdos132.NineQuartetCensus.Binding22.geometry182.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry182.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry182.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding22.geometry182.circles=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry182.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding22.geometry182.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding22.row182_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row182 Erdos132.IntegralProjection.Page07.model182 Erdos132.IntegralProjection.Page07.old182 Erdos132.IntegralAnchor.Page22.row182 Erdos132.NineQuartetCensus.Binding22.geometry182
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page07.row182_consistent (by decide)
    Erdos132.NineProjective.Page11.row182_checked Erdos132.IntegralProjection.Page07.row182_checked
    align Erdos132.NineQuartetCensus.Page22.row182 Erdos132.NineQuartetCensus.Binding22.labels182 geometry counts Erdos132.NineQuartetCensus.Page22.row182_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row182_three

end Erdos132.NineQuartetCensus.Physical22
