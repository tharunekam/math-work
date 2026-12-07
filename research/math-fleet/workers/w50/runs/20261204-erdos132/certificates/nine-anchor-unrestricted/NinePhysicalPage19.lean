import NineCoreRealization
import NineLowerPage19
import NineQuartetPage19
import IntegralBindingPage06

namespace Erdos132.NineQuartetCensus.Physical19
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row155_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6da1684dab5b760b5b102113408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row155.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower19.row155_checked
  have info : Erdos132.NineQuartetCensus.Binding19.geometry155.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry155.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry155.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding19.geometry155.circles=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry155.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry155.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding19.row155_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row155 Erdos132.IntegralProjection.Page06.model155 Erdos132.IntegralProjection.Page06.old155 Erdos132.IntegralAnchor.Page19.row155 Erdos132.NineQuartetCensus.Binding19.geometry155
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page06.row155_consistent (by decide)
    Erdos132.NineProjective.Page09.row155_checked Erdos132.IntegralProjection.Page06.row155_checked
    align Erdos132.NineQuartetCensus.Page19.row155 Erdos132.NineQuartetCensus.Binding19.labels155 geometry counts Erdos132.NineQuartetCensus.Page19.row155_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row155_three

theorem row156_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d04930d864b6084416ec41b408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row156.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower19.row156_checked
  have info : Erdos132.NineQuartetCensus.Binding19.geometry156.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry156.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry156.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding19.geometry156.circles=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry156.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry156.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding19.row156_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row156 Erdos132.IntegralProjection.Page06.model156 Erdos132.IntegralProjection.Page06.old156 Erdos132.IntegralAnchor.Page19.row156 Erdos132.NineQuartetCensus.Binding19.geometry156
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page06.row156_consistent (by decide)
    Erdos132.NineProjective.Page09.row156_checked Erdos132.IntegralProjection.Page06.row156_checked
    align Erdos132.NineQuartetCensus.Page19.row156 Erdos132.NineQuartetCensus.Binding19.labels156 geometry counts Erdos132.NineQuartetCensus.Page19.row156_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row156_three

theorem row158_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9048a28038e08e3a224c80a3408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row158.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower19.row158_checked
  have info : Erdos132.NineQuartetCensus.Binding19.geometry158.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry158.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry158.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding19.geometry158.circles=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry158.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry158.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding19.row158_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row158 Erdos132.IntegralProjection.Page06.model158 Erdos132.IntegralProjection.Page06.old158 Erdos132.IntegralAnchor.Page19.row158 Erdos132.NineQuartetCensus.Binding19.geometry158
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page06.row158_consistent (by decide)
    Erdos132.NineProjective.Page09.row158_checked Erdos132.IntegralProjection.Page06.row158_checked
    align Erdos132.NineQuartetCensus.Page19.row158 Erdos132.NineQuartetCensus.Binding19.labels158 geometry counts Erdos132.NineQuartetCensus.Page19.row158_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row158_three

theorem row160_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x11b81b01a4e26d4aa38888a3408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row160.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower19.row160_checked
  have info : Erdos132.NineQuartetCensus.Binding19.geometry160.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry160.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry160.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding19.geometry160.circles=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry160.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry160.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding19.row160_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row160 Erdos132.IntegralProjection.Page06.model160 Erdos132.IntegralProjection.Page06.old160 Erdos132.IntegralAnchor.Page19.row160 Erdos132.NineQuartetCensus.Binding19.geometry160
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page06.row160_consistent (by decide)
    Erdos132.NineProjective.Page09.row160_checked Erdos132.IntegralProjection.Page06.row160_checked
    align Erdos132.NineQuartetCensus.Page19.row160 Erdos132.NineQuartetCensus.Binding19.labels160 geometry counts Erdos132.NineQuartetCensus.Page19.row160_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row160_three

theorem row161_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92466424c6a14e2a528c12e3408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row161.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower19.row161_checked
  have info : Erdos132.NineQuartetCensus.Binding19.geometry161.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry161.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry161.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding19.geometry161.circles=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry161.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding19.geometry161.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding19.row161_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row161 Erdos132.IntegralProjection.Page06.model161 Erdos132.IntegralProjection.Page06.old161 Erdos132.IntegralAnchor.Page19.row161 Erdos132.NineQuartetCensus.Binding19.geometry161
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page06.row161_consistent (by decide)
    Erdos132.NineProjective.Page09.row161_checked Erdos132.IntegralProjection.Page06.row161_checked
    align Erdos132.NineQuartetCensus.Page19.row161 Erdos132.NineQuartetCensus.Binding19.labels161 geometry counts Erdos132.NineQuartetCensus.Page19.row161_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row161_three

end Erdos132.NineQuartetCensus.Physical19
