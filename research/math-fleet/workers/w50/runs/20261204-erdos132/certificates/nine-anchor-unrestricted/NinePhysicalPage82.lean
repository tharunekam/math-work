import NineCoreRealization
import NineLowerPage82
import NineQuartetPage82
import IntegralBindingPage27

namespace Erdos132.NineQuartetCensus.Physical82
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row564_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6eb4ea6ab42d604a2c21a014688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row564.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower82.row564_checked
  have info : Erdos132.NineQuartetCensus.Binding82.geometry564.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry564.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry564.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding82.geometry564.circles=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry564.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry564.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding82.row564_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row564 Erdos132.IntegralProjection.Page27.model564 Erdos132.IntegralProjection.Page27.old564 Erdos132.IntegralAnchor.Page82.row564 Erdos132.NineQuartetCensus.Binding82.geometry564
    ⟨1,2,1080⟩ ⟨1,2,1080⟩ _ Erdos132.IntegralReference.Page27.row564_consistent (by decide)
    Erdos132.NineProjective.Page41.row564_checked Erdos132.IntegralProjection.Page27.row564_checked
    align Erdos132.NineQuartetCensus.Page82.row564 Erdos132.NineQuartetCensus.Binding82.labels564 geometry counts Erdos132.NineQuartetCensus.Page82.row564_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row564_three

theorem row565_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d069141548b528420aa414688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row565.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower82.row565_checked
  have info : Erdos132.NineQuartetCensus.Binding82.geometry565.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry565.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry565.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding82.geometry565.circles=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry565.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry565.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding82.row565_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row565 Erdos132.IntegralProjection.Page27.model565 Erdos132.IntegralProjection.Page27.old565 Erdos132.IntegralAnchor.Page82.row565 Erdos132.NineQuartetCensus.Binding82.geometry565
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page27.row565_consistent (by decide)
    Erdos132.NineProjective.Page41.row565_checked Erdos132.IntegralProjection.Page27.row565_checked
    align Erdos132.NineQuartetCensus.Page82.row565 Erdos132.NineQuartetCensus.Binding82.labels565 geometry counts Erdos132.NineQuartetCensus.Page82.row565_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row565_three

theorem row566_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6e46434c34c30d28c3510814688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row566.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower82.row566_checked
  have info : Erdos132.NineQuartetCensus.Binding82.geometry566.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry566.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry566.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding82.geometry566.circles=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry566.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry566.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding82.row566_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row566 Erdos132.IntegralProjection.Page27.model566 Erdos132.IntegralProjection.Page27.old566 Erdos132.IntegralAnchor.Page82.row566 Erdos132.NineQuartetCensus.Binding82.geometry566
    ⟨1,2,180⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page27.row566_consistent (by decide)
    Erdos132.NineProjective.Page41.row566_checked Erdos132.IntegralProjection.Page27.row566_checked
    align Erdos132.NineQuartetCensus.Page82.row566 Erdos132.NineQuartetCensus.Binding82.labels566 geometry counts Erdos132.NineQuartetCensus.Page82.row566_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row566_three

theorem row567_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x48aad3a6461441c11c40a814688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row567.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower82.row567_checked
  have info : Erdos132.NineQuartetCensus.Binding82.geometry567.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry567.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry567.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding82.geometry567.circles=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry567.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry567.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding82.row567_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row567 Erdos132.IntegralProjection.Page27.model567 Erdos132.IntegralProjection.Page27.old567 Erdos132.IntegralAnchor.Page82.row567 Erdos132.NineQuartetCensus.Binding82.geometry567
    ⟨1,2,30⟩ ⟨1,2,30⟩ _ Erdos132.IntegralReference.Page27.row567_consistent (by decide)
    Erdos132.NineProjective.Page41.row567_checked Erdos132.IntegralProjection.Page27.row567_checked
    align Erdos132.NineQuartetCensus.Page82.row567 Erdos132.NineQuartetCensus.Binding82.labels567 geometry counts Erdos132.NineQuartetCensus.Page82.row567_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row567_three

theorem row568_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db0d314355b41ca830ada14688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row568.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower82.row568_checked
  have info : Erdos132.NineQuartetCensus.Binding82.geometry568.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry568.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry568.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding82.geometry568.circles=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry568.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding82.geometry568.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding82.row568_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row568 Erdos132.IntegralProjection.Page27.model568 Erdos132.IntegralProjection.Page27.old568 Erdos132.IntegralAnchor.Page82.row568 Erdos132.NineQuartetCensus.Binding82.geometry568
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page27.row568_consistent (by decide)
    Erdos132.NineProjective.Page41.row568_checked Erdos132.IntegralProjection.Page27.row568_checked
    align Erdos132.NineQuartetCensus.Page82.row568 Erdos132.NineQuartetCensus.Binding82.labels568 geometry counts Erdos132.NineQuartetCensus.Page82.row568_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row568_three

end Erdos132.NineQuartetCensus.Physical82
