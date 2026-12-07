import NineCoreRealization
import NineLowerPage20
import NineQuartetPage20
import IntegralBindingPage06

namespace Erdos132.NineQuartetCensus.Physical20
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row163_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90070461a913894b234c88e3408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row163.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower20.row163_checked
  have info : Erdos132.NineQuartetCensus.Binding20.geometry163.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry163.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry163.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding20.geometry163.circles=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry163.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry163.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding20.row163_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row163 Erdos132.IntegralProjection.Page06.model163 Erdos132.IntegralProjection.Page06.old163 Erdos132.IntegralAnchor.Page20.row163 Erdos132.NineQuartetCensus.Binding20.geometry163
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page06.row163_consistent (by decide)
    Erdos132.NineProjective.Page10.row163_checked Erdos132.IntegralProjection.Page06.row163_checked
    align Erdos132.NineQuartetCensus.Page20.row163 Erdos132.NineQuartetCensus.Binding20.labels163 geometry counts Erdos132.NineQuartetCensus.Page20.row163_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row163_three

theorem row164_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x55245524a55aad56ca8e8ae3408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row164.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower20.row164_checked
  have info : Erdos132.NineQuartetCensus.Binding20.geometry164.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry164.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry164.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding20.geometry164.circles=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry164.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry164.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding20.row164_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row164 Erdos132.IntegralProjection.Page06.model164 Erdos132.IntegralProjection.Page06.old164 Erdos132.IntegralAnchor.Page20.row164 Erdos132.NineQuartetCensus.Binding20.geometry164
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page06.row164_consistent (by decide)
    Erdos132.NineProjective.Page10.row164_checked Erdos132.IntegralProjection.Page06.row164_checked
    align Erdos132.NineQuartetCensus.Page20.row164 Erdos132.NineQuartetCensus.Binding20.labels164 geometry counts Erdos132.NineQuartetCensus.Page20.row164_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row164_three

theorem row165_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x61b09061a8e26e2b224ed523408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row165.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower20.row165_checked
  have info : Erdos132.NineQuartetCensus.Binding20.geometry165.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry165.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry165.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding20.geometry165.circles=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry165.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry165.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding20.row165_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row165 Erdos132.IntegralProjection.Page06.model165 Erdos132.IntegralProjection.Page06.old165 Erdos132.IntegralAnchor.Page20.row165 Erdos132.NineQuartetCensus.Binding20.geometry165
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page06.row165_consistent (by decide)
    Erdos132.NineProjective.Page10.row165_checked Erdos132.IntegralProjection.Page06.row165_checked
    align Erdos132.NineQuartetCensus.Page20.row165 Erdos132.NineQuartetCensus.Binding20.labels165 geometry counts Erdos132.NineQuartetCensus.Page20.row165_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row165_three

theorem row166_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db55d6d3a656a46ab954b23408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row166.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower20.row166_checked
  have info : Erdos132.NineQuartetCensus.Binding20.geometry166.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry166.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry166.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding20.geometry166.circles=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry166.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry166.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding20.row166_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row166 Erdos132.IntegralProjection.Page06.model166 Erdos132.IntegralProjection.Page06.old166 Erdos132.IntegralAnchor.Page20.row166 Erdos132.NineQuartetCensus.Binding20.geometry166
    ⟨1,2,4860⟩ ⟨1,2,4860⟩ _ Erdos132.IntegralReference.Page06.row166_consistent (by decide)
    Erdos132.NineProjective.Page10.row166_checked Erdos132.IntegralProjection.Page06.row166_checked
    align Erdos132.NineQuartetCensus.Page20.row166 Erdos132.NineQuartetCensus.Binding20.labels166 geometry counts Erdos132.NineQuartetCensus.Page20.row166_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row166_three

theorem row167_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49252255456ab20515500163408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page10.row167.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower20.row167_checked
  have info : Erdos132.NineQuartetCensus.Binding20.geometry167.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry167.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry167.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding20.geometry167.circles=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry167.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding20.geometry167.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding20.row167_checked
  exact realized_nine_core Erdos132.NineProjective.Page10.row167 Erdos132.IntegralProjection.Page06.model167 Erdos132.IntegralProjection.Page06.old167 Erdos132.IntegralAnchor.Page20.row167 Erdos132.NineQuartetCensus.Binding20.geometry167
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page06.row167_consistent (by decide)
    Erdos132.NineProjective.Page10.row167_checked Erdos132.IntegralProjection.Page06.row167_checked
    align Erdos132.NineQuartetCensus.Page20.row167 Erdos132.NineQuartetCensus.Binding20.labels167 geometry counts Erdos132.NineQuartetCensus.Page20.row167_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row167_three

end Erdos132.NineQuartetCensus.Physical20
