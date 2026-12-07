import NineCoreRealization
import NineLowerPage29
import NineQuartetPage29
import IntegralBindingPage09

namespace Erdos132.NineQuartetCensus.Physical29
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row221_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49371c69045a419ac94a48da448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row221.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower29.row221_checked
  have info : Erdos132.NineQuartetCensus.Binding29.geometry221.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry221.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry221.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding29.geometry221.circles=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry221.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry221.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding29.row221_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row221 Erdos132.IntegralProjection.Page09.model221 Erdos132.IntegralProjection.Page09.old221 Erdos132.IntegralAnchor.Page29.row221 Erdos132.NineQuartetCensus.Binding29.geometry221
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page09.row221_consistent (by decide)
    Erdos132.NineProjective.Page14.row221_checked Erdos132.IntegralProjection.Page09.row221_checked
    align Erdos132.NineQuartetCensus.Page29.row221 Erdos132.NineQuartetCensus.Binding29.labels221 geometry counts Erdos132.NineQuartetCensus.Page29.row221_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row221_three

theorem row222_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb55b2ca94ae2b235126ed8da448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row222.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower29.row222_checked
  have info : Erdos132.NineQuartetCensus.Binding29.geometry222.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry222.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry222.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding29.geometry222.circles=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry222.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry222.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding29.row222_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row222 Erdos132.IntegralProjection.Page09.model222 Erdos132.IntegralProjection.Page09.old222 Erdos132.IntegralAnchor.Page29.row222 Erdos132.NineQuartetCensus.Binding29.geometry222
    ⟨1,2,5040⟩ ⟨1,2,5040⟩ _ Erdos132.IntegralReference.Page09.row222_consistent (by decide)
    Erdos132.NineProjective.Page14.row222_checked Erdos132.IntegralProjection.Page09.row222_checked
    align Erdos132.NineQuartetCensus.Page29.row222 Erdos132.NineQuartetCensus.Binding29.labels222 geometry counts Erdos132.NineQuartetCensus.Page29.row222_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row222_three

theorem row224_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6bb6baaa72aaec36b49b91a448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row224.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower29.row224_checked
  have info : Erdos132.NineQuartetCensus.Binding29.geometry224.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry224.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry224.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding29.geometry224.circles=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry224.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry224.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding29.row224_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row224 Erdos132.IntegralProjection.Page09.model224 Erdos132.IntegralProjection.Page09.old224 Erdos132.IntegralAnchor.Page29.row224 Erdos132.NineQuartetCensus.Binding29.geometry224
    ⟨1,2,36⟩ ⟨1,2,36⟩ _ Erdos132.IntegralReference.Page09.row224_consistent (by decide)
    Erdos132.NineProjective.Page14.row224_checked Erdos132.IntegralProjection.Page09.row224_checked
    align Erdos132.NineQuartetCensus.Page29.row224 Erdos132.NineQuartetCensus.Binding29.labels224 geometry counts Erdos132.NineQuartetCensus.Page29.row224_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row224_three

theorem row226_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92c32186436486535c252b1a448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row226.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower29.row226_checked
  have info : Erdos132.NineQuartetCensus.Binding29.geometry226.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry226.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry226.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding29.geometry226.circles=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry226.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry226.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding29.row226_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row226 Erdos132.IntegralProjection.Page09.model226 Erdos132.IntegralProjection.Page09.old226 Erdos132.IntegralAnchor.Page29.row226 Erdos132.NineQuartetCensus.Binding29.geometry226
    ⟨1,2,120⟩ ⟨1,2,240⟩ _ Erdos132.IntegralReference.Page09.row226_consistent (by decide)
    Erdos132.NineProjective.Page14.row226_checked Erdos132.IntegralProjection.Page09.row226_checked
    align Erdos132.NineQuartetCensus.Page29.row226 Erdos132.NineQuartetCensus.Binding29.labels226 geometry counts Erdos132.NineQuartetCensus.Page29.row226_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row226_three

theorem row227_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4926686594114c40e85612c3448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row227.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower29.row227_checked
  have info : Erdos132.NineQuartetCensus.Binding29.geometry227.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry227.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry227.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding29.geometry227.circles=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry227.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding29.geometry227.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding29.row227_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row227 Erdos132.IntegralProjection.Page09.model227 Erdos132.IntegralProjection.Page09.old227 Erdos132.IntegralAnchor.Page29.row227 Erdos132.NineQuartetCensus.Binding29.geometry227
    ⟨1,4,3780⟩ ⟨1,4,3780⟩ _ Erdos132.IntegralReference.Page09.row227_consistent (by decide)
    Erdos132.NineProjective.Page14.row227_checked Erdos132.IntegralProjection.Page09.row227_checked
    align Erdos132.NineQuartetCensus.Page29.row227 Erdos132.NineQuartetCensus.Binding29.labels227 geometry counts Erdos132.NineQuartetCensus.Page29.row227_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row227_three

end Erdos132.NineQuartetCensus.Physical29
