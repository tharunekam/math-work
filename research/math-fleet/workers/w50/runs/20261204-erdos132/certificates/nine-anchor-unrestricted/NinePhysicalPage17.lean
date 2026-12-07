import NineCoreRealization
import NineLowerPage17
import NineQuartetPage17
import IntegralBindingPage05

namespace Erdos132.NineQuartetCensus.Physical17
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row145_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6ab6aadd54d68d96a6d2319408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row145.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower17.row145_checked
  have info : Erdos132.NineQuartetCensus.Binding17.geometry145.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry145.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry145.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding17.geometry145.circles=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry145.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry145.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding17.row145_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row145 Erdos132.IntegralProjection.Page05.model145 Erdos132.IntegralProjection.Page05.old145 Erdos132.IntegralAnchor.Page17.row145 Erdos132.NineQuartetCensus.Binding17.geometry145
    ⟨1,2,3150⟩ ⟨1,2,3150⟩ _ Erdos132.IntegralReference.Page05.row145_consistent (by decide)
    Erdos132.NineProjective.Page08.row145_checked Erdos132.IntegralProjection.Page05.row145_checked
    align Erdos132.NineQuartetCensus.Page17.row145 Erdos132.NineQuartetCensus.Binding17.labels145 geometry counts Erdos132.NineQuartetCensus.Page17.row145_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row145_three

theorem row146_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2c36992cb4b70d6cc719408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row146.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower17.row146_checked
  have info : Erdos132.NineQuartetCensus.Binding17.geometry146.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry146.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry146.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding17.geometry146.circles=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry146.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry146.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding17.row146_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row146 Erdos132.IntegralProjection.Page05.model146 Erdos132.IntegralProjection.Page05.old146 Erdos132.IntegralAnchor.Page17.row146 Erdos132.NineQuartetCensus.Binding17.geometry146
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page05.row146_consistent (by decide)
    Erdos132.NineProjective.Page08.row146_checked Erdos132.IntegralProjection.Page05.row146_checked
    align Erdos132.NineQuartetCensus.Page17.row146 Erdos132.NineQuartetCensus.Binding17.labels146 geometry counts Erdos132.NineQuartetCensus.Page17.row146_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row146_three

theorem row147_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6da61195845c45c0500c240a408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row147.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower17.row147_checked
  have info : Erdos132.NineQuartetCensus.Binding17.geometry147.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry147.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry147.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding17.geometry147.circles=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry147.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry147.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding17.row147_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row147 Erdos132.IntegralProjection.Page05.model147 Erdos132.IntegralProjection.Page05.old147 Erdos132.IntegralAnchor.Page17.row147 Erdos132.NineQuartetCensus.Binding17.geometry147
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page05.row147_consistent (by decide)
    Erdos132.NineProjective.Page08.row147_checked Erdos132.IntegralProjection.Page05.row147_checked
    align Erdos132.NineQuartetCensus.Page17.row147 Erdos132.NineQuartetCensus.Binding17.labels147 geometry counts Erdos132.NineQuartetCensus.Page17.row147_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row147_three

theorem row148_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x24928c48a30a02188c20381a408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row148.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower17.row148_checked
  have info : Erdos132.NineQuartetCensus.Binding17.geometry148.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry148.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry148.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding17.geometry148.circles=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry148.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry148.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding17.row148_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row148 Erdos132.IntegralProjection.Page05.model148 Erdos132.IntegralProjection.Page05.old148 Erdos132.IntegralAnchor.Page17.row148 Erdos132.NineQuartetCensus.Binding17.geometry148
    ⟨1,2,270⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page05.row148_consistent (by decide)
    Erdos132.NineProjective.Page08.row148_checked Erdos132.IntegralProjection.Page05.row148_checked
    align Erdos132.NineQuartetCensus.Page17.row148 Erdos132.NineQuartetCensus.Binding17.labels148 geometry counts Erdos132.NineQuartetCensus.Page17.row148_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row148_three

theorem row149_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x48a69a0526495426c25442c3408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page08.row149.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower17.row149_checked
  have info : Erdos132.NineQuartetCensus.Binding17.geometry149.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry149.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry149.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding17.geometry149.circles=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry149.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding17.geometry149.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding17.row149_checked
  exact realized_nine_core Erdos132.NineProjective.Page08.row149 Erdos132.IntegralProjection.Page05.model149 Erdos132.IntegralProjection.Page05.old149 Erdos132.IntegralAnchor.Page17.row149 Erdos132.NineQuartetCensus.Binding17.geometry149
    ⟨1,2,540⟩ ⟨1,2,1080⟩ _ Erdos132.IntegralReference.Page05.row149_consistent (by decide)
    Erdos132.NineProjective.Page08.row149_checked Erdos132.IntegralProjection.Page05.row149_checked
    align Erdos132.NineQuartetCensus.Page17.row149 Erdos132.NineQuartetCensus.Binding17.labels149 geometry counts Erdos132.NineQuartetCensus.Page17.row149_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row149_three

end Erdos132.NineQuartetCensus.Physical17
