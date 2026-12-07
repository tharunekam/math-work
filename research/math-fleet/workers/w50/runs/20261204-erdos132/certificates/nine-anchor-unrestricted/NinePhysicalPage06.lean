import NineCoreRealization
import NineLowerPage06
import NineQuartetPage06
import IntegralBindingPage02

namespace Erdos132.NineQuartetCensus.Physical06
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row58_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da9536a34ab4a95531191a240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row58.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower06.row58_checked
  have info : Erdos132.NineQuartetCensus.Binding06.geometry58.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry58.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry58.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding06.geometry58.circles=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry58.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry58.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding06.row58_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row58 Erdos132.IntegralProjection.Page02.model58 Erdos132.IntegralProjection.Page02.old58 Erdos132.IntegralAnchor.Page06.row58 Erdos132.NineQuartetCensus.Binding06.geometry58
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page02.row58_consistent (by decide)
    Erdos132.NineProjective.Page03.row58_checked Erdos132.IntegralProjection.Page02.row58_checked
    align Erdos132.NineQuartetCensus.Page06.row58 Erdos132.NineQuartetCensus.Binding06.labels58 geometry counts Erdos132.NineQuartetCensus.Page06.row58_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row58_three

theorem row59_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9088a405172850b080251048440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row59.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower06.row59_checked
  have info : Erdos132.NineQuartetCensus.Binding06.geometry59.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry59.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry59.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding06.geometry59.circles=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry59.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry59.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding06.row59_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row59 Erdos132.IntegralProjection.Page02.model59 Erdos132.IntegralProjection.Page02.old59 Erdos132.IntegralAnchor.Page06.row59 Erdos132.NineQuartetCensus.Binding06.geometry59
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page02.row59_consistent (by decide)
    Erdos132.NineProjective.Page03.row59_checked Erdos132.IntegralProjection.Page02.row59_checked
    align Erdos132.NineQuartetCensus.Page06.row59 Erdos132.NineQuartetCensus.Binding06.labels59 geometry counts Erdos132.NineQuartetCensus.Page06.row59_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row59_three

theorem row60_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x24932164c2c18cb8cc8408c8440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row60.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower06.row60_checked
  have info : Erdos132.NineQuartetCensus.Binding06.geometry60.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry60.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry60.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding06.geometry60.circles=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry60.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry60.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding06.row60_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row60 Erdos132.IntegralProjection.Page02.model60 Erdos132.IntegralProjection.Page02.old60 Erdos132.IntegralAnchor.Page06.row60 Erdos132.NineQuartetCensus.Binding06.geometry60
    ⟨1,2,630⟩ ⟨1,2,630⟩ _ Erdos132.IntegralReference.Page02.row60_consistent (by decide)
    Erdos132.NineProjective.Page03.row60_checked Erdos132.IntegralProjection.Page02.row60_checked
    align Erdos132.NineQuartetCensus.Page06.row60 Erdos132.NineQuartetCensus.Binding06.labels60 geometry counts Erdos132.NineQuartetCensus.Page06.row60_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row60_three

theorem row63_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db69a71a8d27188840e5898440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row63.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower06.row63_checked
  have info : Erdos132.NineQuartetCensus.Binding06.geometry63.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry63.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry63.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding06.geometry63.circles=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry63.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry63.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding06.row63_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row63 Erdos132.IntegralProjection.Page02.model63 Erdos132.IntegralProjection.Page02.old63 Erdos132.IntegralAnchor.Page06.row63 Erdos132.NineQuartetCensus.Binding06.geometry63
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page02.row63_consistent (by decide)
    Erdos132.NineProjective.Page03.row63_checked Erdos132.IntegralProjection.Page02.row63_checked
    align Erdos132.NineQuartetCensus.Page06.row63 Erdos132.NineQuartetCensus.Binding06.labels63 geometry counts Erdos132.NineQuartetCensus.Page06.row63_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row63_three

theorem row64_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb45b6aa15218a51a0a363089440 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page03.row64.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower06.row64_checked
  have info : Erdos132.NineQuartetCensus.Binding06.geometry64.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry64.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry64.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding06.geometry64.circles=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry64.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding06.geometry64.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding06.row64_checked
  exact realized_nine_core Erdos132.NineProjective.Page03.row64 Erdos132.IntegralProjection.Page02.model64 Erdos132.IntegralProjection.Page02.old64 Erdos132.IntegralAnchor.Page06.row64 Erdos132.NineQuartetCensus.Binding06.geometry64
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page02.row64_consistent (by decide)
    Erdos132.NineProjective.Page03.row64_checked Erdos132.IntegralProjection.Page02.row64_checked
    align Erdos132.NineQuartetCensus.Page06.row64 Erdos132.NineQuartetCensus.Binding06.labels64 geometry counts Erdos132.NineQuartetCensus.Page06.row64_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row64_three

end Erdos132.NineQuartetCensus.Physical06
