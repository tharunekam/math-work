import NineCoreRealization
import NineLowerPage57
import NineQuartetPage57
import IntegralBindingPage19

namespace Erdos132.NineQuartetCensus.Physical57
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row401_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d36b34dac1ac02d03642c0688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row401.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower57.row401_checked
  have info : Erdos132.NineQuartetCensus.Binding57.geometry401.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry401.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry401.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding57.geometry401.circles=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry401.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry401.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding57.row401_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row401 Erdos132.IntegralProjection.Page19.model401 Erdos132.IntegralProjection.Page19.old401 Erdos132.IntegralAnchor.Page57.row401 Erdos132.NineQuartetCensus.Binding57.geometry401
    ⟨1,2,3150⟩ ⟨1,2,3150⟩ _ Erdos132.IntegralReference.Page19.row401_consistent (by decide)
    Erdos132.NineProjective.Page28.row401_checked Erdos132.IntegralProjection.Page19.row401_checked
    align Erdos132.NineQuartetCensus.Page57.row401 Erdos132.NineQuartetCensus.Binding57.labels401 geometry counts Erdos132.NineQuartetCensus.Page57.row401_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row401_three

theorem row402_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x2492cb4507030822d100b500688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row402.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower57.row402_checked
  have info : Erdos132.NineQuartetCensus.Binding57.geometry402.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry402.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry402.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding57.geometry402.circles=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry402.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry402.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding57.row402_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row402 Erdos132.IntegralProjection.Page19.model402 Erdos132.IntegralProjection.Page19.old402 Erdos132.IntegralAnchor.Page57.row402 Erdos132.NineQuartetCensus.Binding57.geometry402
    ⟨1,2,1260⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page19.row402_consistent (by decide)
    Erdos132.NineProjective.Page28.row402_checked Erdos132.IntegralProjection.Page19.row402_checked
    align Erdos132.NineQuartetCensus.Page57.row402 Erdos132.NineQuartetCensus.Binding57.labels402 geometry counts Erdos132.NineQuartetCensus.Page57.row402_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row402_three

theorem row403_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x2492cba593431458e901bb00688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row403.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower57.row403_checked
  have info : Erdos132.NineQuartetCensus.Binding57.geometry403.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry403.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry403.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding57.geometry403.circles=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry403.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry403.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding57.row403_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row403 Erdos132.IntegralProjection.Page19.model403 Erdos132.IntegralProjection.Page19.old403 Erdos132.IntegralAnchor.Page57.row403 Erdos132.NineQuartetCensus.Binding57.geometry403
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page19.row403_consistent (by decide)
    Erdos132.NineProjective.Page28.row403_checked Erdos132.IntegralProjection.Page19.row403_checked
    align Erdos132.NineQuartetCensus.Page57.row403 Erdos132.NineQuartetCensus.Binding57.labels403 geometry counts Erdos132.NineQuartetCensus.Page57.row403_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row403_three

theorem row404_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa0b95232160069009389c848688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row404.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower57.row404_checked
  have info : Erdos132.NineQuartetCensus.Binding57.geometry404.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry404.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry404.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding57.geometry404.circles=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry404.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry404.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding57.row404_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row404 Erdos132.IntegralProjection.Page19.model404 Erdos132.IntegralProjection.Page19.old404 Erdos132.IntegralAnchor.Page57.row404 Erdos132.NineQuartetCensus.Binding57.geometry404
    ⟨1,2,1260⟩ ⟨1,2,3780⟩ _ Erdos132.IntegralReference.Page19.row404_consistent (by decide)
    Erdos132.NineProjective.Page28.row404_checked Erdos132.IntegralProjection.Page19.row404_checked
    align Erdos132.NineQuartetCensus.Page57.row404 Erdos132.NineQuartetCensus.Binding57.labels404 geometry counts Erdos132.NineQuartetCensus.Page57.row404_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row404_three

theorem row405_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2ca6c364a6830d143108688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page28.row405.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower57.row405_checked
  have info : Erdos132.NineQuartetCensus.Binding57.geometry405.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry405.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry405.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding57.geometry405.circles=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry405.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding57.geometry405.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding57.row405_checked
  exact realized_nine_core Erdos132.NineProjective.Page28.row405 Erdos132.IntegralProjection.Page19.model405 Erdos132.IntegralProjection.Page19.old405 Erdos132.IntegralAnchor.Page57.row405 Erdos132.NineQuartetCensus.Binding57.geometry405
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page19.row405_consistent (by decide)
    Erdos132.NineProjective.Page28.row405_checked Erdos132.IntegralProjection.Page19.row405_checked
    align Erdos132.NineQuartetCensus.Page57.row405 Erdos132.NineQuartetCensus.Binding57.labels405 geometry counts Erdos132.NineQuartetCensus.Page57.row405_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row405_three

end Erdos132.NineQuartetCensus.Physical57
