import NineCoreRealization
import NineLowerPage21
import NineQuartetPage21
import IntegralBindingPage07

namespace Erdos132.NineQuartetCensus.Physical21
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row168_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x552a2241252a813b63404163408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row168.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower21.row168_checked
  have info : Erdos132.NineQuartetCensus.Binding21.geometry168.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry168.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry168.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding21.geometry168.circles=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry168.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry168.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding21.row168_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row168 Erdos132.IntegralProjection.Page07.model168 Erdos132.IntegralProjection.Page07.old168 Erdos132.IntegralAnchor.Page21.row168 Erdos132.NineQuartetCensus.Binding21.geometry168
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page07.row168_consistent (by decide)
    Erdos132.NineProjective.Page10.row168_checked Erdos132.IntegralProjection.Page07.row168_checked
    align Erdos132.NineQuartetCensus.Page21.row168 Erdos132.NineQuartetCensus.Binding21.labels168 geometry counts Erdos132.NineQuartetCensus.Page21.row168_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row168_three

theorem row169_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dc6dd85ca5c761b61263363408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row169.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower21.row169_checked
  have info : Erdos132.NineQuartetCensus.Binding21.geometry169.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry169.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry169.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding21.geometry169.circles=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry169.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry169.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding21.row169_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row169 Erdos132.IntegralProjection.Page07.model169 Erdos132.IntegralProjection.Page07.old169 Erdos132.IntegralAnchor.Page21.row169 Erdos132.NineQuartetCensus.Binding21.geometry169
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page07.row169_consistent (by decide)
    Erdos132.NineProjective.Page10.row169_checked Erdos132.IntegralProjection.Page07.row169_checked
    align Erdos132.NineQuartetCensus.Page21.row169 Erdos132.NineQuartetCensus.Binding21.labels169 geometry counts Erdos132.NineQuartetCensus.Page21.row169_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row169_three

theorem row170_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9658257258c40ddaeb811763408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row170.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower21.row170_checked
  have info : Erdos132.NineQuartetCensus.Binding21.geometry170.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry170.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry170.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding21.geometry170.circles=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry170.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry170.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding21.row170_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row170 Erdos132.IntegralProjection.Page07.model170 Erdos132.IntegralProjection.Page07.old170 Erdos132.IntegralAnchor.Page21.row170 Erdos132.NineQuartetCensus.Binding21.geometry170
    ⟨1,2,72⟩ ⟨1,2,72⟩ _ Erdos132.IntegralReference.Page07.row170_consistent (by decide)
    Erdos132.NineProjective.Page10.row170_checked Erdos132.IntegralProjection.Page07.row170_checked
    align Erdos132.NineQuartetCensus.Page21.row170 Erdos132.NineQuartetCensus.Binding21.labels170 geometry counts Erdos132.NineQuartetCensus.Page21.row170_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row170_three

theorem row172_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24934d64bb4b36c55991c963408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row172.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower21.row172_checked
  have info : Erdos132.NineQuartetCensus.Binding21.geometry172.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry172.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry172.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding21.geometry172.circles=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry172.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry172.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding21.row172_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row172 Erdos132.IntegralProjection.Page07.model172 Erdos132.IntegralProjection.Page07.old172 Erdos132.IntegralAnchor.Page21.row172 Erdos132.NineQuartetCensus.Binding21.geometry172
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page07.row172_consistent (by decide)
    Erdos132.NineProjective.Page10.row172_checked Erdos132.IntegralProjection.Page07.row172_checked
    align Erdos132.NineQuartetCensus.Page21.row172 Erdos132.NineQuartetCensus.Binding21.labels172 geometry counts Erdos132.NineQuartetCensus.Page21.row172_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row172_three

theorem row173_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49256a69569aa9caea905963408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row173.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower21.row173_checked
  have info : Erdos132.NineQuartetCensus.Binding21.geometry173.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry173.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry173.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding21.geometry173.circles=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry173.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding21.geometry173.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding21.row173_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row173 Erdos132.IntegralProjection.Page07.model173 Erdos132.IntegralProjection.Page07.old173 Erdos132.IntegralAnchor.Page21.row173 Erdos132.NineQuartetCensus.Binding21.geometry173
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page07.row173_consistent (by decide)
    Erdos132.NineProjective.Page10.row173_checked Erdos132.IntegralProjection.Page07.row173_checked
    align Erdos132.NineQuartetCensus.Page21.row173 Erdos132.NineQuartetCensus.Binding21.labels173 geometry counts Erdos132.NineQuartetCensus.Page21.row173_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row173_three

end Erdos132.NineQuartetCensus.Physical21
