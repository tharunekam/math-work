import NineCoreRealization
import NineLowerPage27
import NineQuartetPage27
import IntegralBindingPage09

namespace Erdos132.NineQuartetCensus.Physical27
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row205_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x7128d26d12a148cada5246c9448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row205.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower27.row205_checked
  have info : Erdos132.NineQuartetCensus.Binding27.geometry205.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry205.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry205.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding27.geometry205.circles=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry205.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry205.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding27.row205_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row205 Erdos132.IntegralProjection.Page09.model205 Erdos132.IntegralProjection.Page09.old205 Erdos132.IntegralAnchor.Page27.row205 Erdos132.NineQuartetCensus.Binding27.geometry205
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page09.row205_consistent (by decide)
    Erdos132.NineProjective.Page13.row205_checked Erdos132.IntegralProjection.Page09.row205_checked
    align Erdos132.NineQuartetCensus.Page27.row205 Erdos132.NineQuartetCensus.Binding27.labels205 geometry counts Erdos132.NineQuartetCensus.Page27.row205_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row205_three

theorem row207_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db4db5146cb51330a7598d1448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row207.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower27.row207_checked
  have info : Erdos132.NineQuartetCensus.Binding27.geometry207.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry207.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry207.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding27.geometry207.circles=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry207.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry207.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding27.row207_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row207 Erdos132.IntegralProjection.Page09.model207 Erdos132.IntegralProjection.Page09.old207 Erdos132.IntegralAnchor.Page27.row207 Erdos132.NineQuartetCensus.Binding27.geometry207
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page09.row207_consistent (by decide)
    Erdos132.NineProjective.Page13.row207_checked Erdos132.IntegralProjection.Page09.row207_checked
    align Erdos132.NineQuartetCensus.Page27.row207 Erdos132.NineQuartetCensus.Binding27.labels207 geometry counts Erdos132.NineQuartetCensus.Page27.row207_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row207_three

theorem row208_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d26dbb496db64c059689659448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row208.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower27.row208_checked
  have info : Erdos132.NineQuartetCensus.Binding27.geometry208.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry208.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry208.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding27.geometry208.circles=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry208.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry208.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding27.row208_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row208 Erdos132.IntegralProjection.Page09.model208 Erdos132.IntegralProjection.Page09.old208 Erdos132.IntegralAnchor.Page27.row208 Erdos132.NineQuartetCensus.Binding27.geometry208
    ⟨1,2,96⟩ ⟨1,2,96⟩ _ Erdos132.IntegralReference.Page09.row208_consistent (by decide)
    Erdos132.NineProjective.Page13.row208_checked Erdos132.IntegralProjection.Page09.row208_checked
    align Erdos132.NineQuartetCensus.Page27.row208 Erdos132.NineQuartetCensus.Binding27.labels208 geometry counts Erdos132.NineQuartetCensus.Page27.row208_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row208_three

theorem row209_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49a41201049b54020a2dc0d9448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row209.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower27.row209_checked
  have info : Erdos132.NineQuartetCensus.Binding27.geometry209.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry209.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry209.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding27.geometry209.circles=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry209.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry209.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding27.row209_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row209 Erdos132.IntegralProjection.Page09.model209 Erdos132.IntegralProjection.Page09.old209 Erdos132.IntegralAnchor.Page27.row209 Erdos132.NineQuartetCensus.Binding27.geometry209
    ⟨1,2,450⟩ ⟨1,2,450⟩ _ Erdos132.IntegralReference.Page09.row209_consistent (by decide)
    Erdos132.NineProjective.Page13.row209_checked Erdos132.IntegralProjection.Page09.row209_checked
    align Erdos132.NineQuartetCensus.Page27.row209 Erdos132.NineQuartetCensus.Binding27.labels209 geometry counts Erdos132.NineQuartetCensus.Page27.row209_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row209_three

theorem row210_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6eb69a6db4aab4975c451b19448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page13.row210.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower27.row210_checked
  have info : Erdos132.NineQuartetCensus.Binding27.geometry210.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry210.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry210.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding27.geometry210.circles=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry210.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding27.geometry210.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding27.row210_checked
  exact realized_nine_core Erdos132.NineProjective.Page13.row210 Erdos132.IntegralProjection.Page09.model210 Erdos132.IntegralProjection.Page09.old210 Erdos132.IntegralAnchor.Page27.row210 Erdos132.NineQuartetCensus.Binding27.geometry210
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page09.row210_consistent (by decide)
    Erdos132.NineProjective.Page13.row210_checked Erdos132.IntegralProjection.Page09.row210_checked
    align Erdos132.NineQuartetCensus.Page27.row210 Erdos132.NineQuartetCensus.Binding27.labels210 geometry counts Erdos132.NineQuartetCensus.Page27.row210_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row210_three

end Erdos132.NineQuartetCensus.Physical27
