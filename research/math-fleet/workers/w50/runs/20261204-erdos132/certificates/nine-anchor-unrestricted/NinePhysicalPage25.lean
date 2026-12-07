import NineCoreRealization
import NineLowerPage25
import NineQuartetPage25
import IntegralBindingPage08

namespace Erdos132.NineQuartetCensus.Physical25
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row195_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d62d00255ba202c548b51a248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row195.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower25.row195_checked
  have info : Erdos132.NineQuartetCensus.Binding25.geometry195.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry195.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry195.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding25.geometry195.circles=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry195.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry195.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding25.row195_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row195 Erdos132.IntegralProjection.Page08.model195 Erdos132.IntegralProjection.Page08.old195 Erdos132.IntegralAnchor.Page25.row195 Erdos132.NineQuartetCensus.Binding25.geometry195
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page08.row195_consistent (by decide)
    Erdos132.NineProjective.Page12.row195_checked Erdos132.IntegralProjection.Page08.row195_checked
    align Erdos132.NineQuartetCensus.Page25.row195 Erdos132.NineQuartetCensus.Binding25.labels195 geometry counts Erdos132.NineQuartetCensus.Page25.row195_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row195_three

theorem row196_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6e36dd71bb20450208053008448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row196.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower25.row196_checked
  have info : Erdos132.NineQuartetCensus.Binding25.geometry196.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry196.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry196.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding25.geometry196.circles=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry196.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry196.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding25.row196_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row196 Erdos132.IntegralProjection.Page08.model196 Erdos132.IntegralProjection.Page08.old196 Erdos132.IntegralAnchor.Page25.row196 Erdos132.NineQuartetCensus.Binding25.geometry196
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page08.row196_consistent (by decide)
    Erdos132.NineProjective.Page12.row196_checked Erdos132.IntegralProjection.Page08.row196_checked
    align Erdos132.NineQuartetCensus.Page25.row196 Erdos132.NineQuartetCensus.Binding25.labels196 geometry counts Erdos132.NineQuartetCensus.Page25.row196_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row196_three

theorem row197_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x611ad96db8820582a30420c8448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row197.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower25.row197_checked
  have info : Erdos132.NineQuartetCensus.Binding25.geometry197.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry197.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry197.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding25.geometry197.circles=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry197.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry197.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding25.row197_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row197 Erdos132.IntegralProjection.Page08.model197 Erdos132.IntegralProjection.Page08.old197 Erdos132.IntegralAnchor.Page25.row197 Erdos132.NineQuartetCensus.Binding25.geometry197
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page08.row197_consistent (by decide)
    Erdos132.NineProjective.Page12.row197_checked Erdos132.IntegralProjection.Page08.row197_checked
    align Erdos132.NineQuartetCensus.Page25.row197 Erdos132.NineQuartetCensus.Binding25.labels197 geometry counts Erdos132.NineQuartetCensus.Page25.row197_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row197_three

theorem row198_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4355d5180d868a26204b458448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row198.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower25.row198_checked
  have info : Erdos132.NineQuartetCensus.Binding25.geometry198.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry198.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry198.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding25.geometry198.circles=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry198.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry198.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding25.row198_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row198 Erdos132.IntegralProjection.Page08.model198 Erdos132.IntegralProjection.Page08.old198 Erdos132.IntegralAnchor.Page25.row198 Erdos132.NineQuartetCensus.Binding25.geometry198
    ⟨1,2,2520⟩ ⟨1,2,5040⟩ _ Erdos132.IntegralReference.Page08.row198_consistent (by decide)
    Erdos132.NineProjective.Page12.row198_checked Erdos132.IntegralProjection.Page08.row198_checked
    align Erdos132.NineQuartetCensus.Page25.row198 Erdos132.NineQuartetCensus.Binding25.labels198 geometry counts Erdos132.NineQuartetCensus.Page25.row198_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row198_three

theorem row199_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4aa2d332b6944800da409698448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row199.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower25.row199_checked
  have info : Erdos132.NineQuartetCensus.Binding25.geometry199.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry199.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry199.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding25.geometry199.circles=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry199.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding25.geometry199.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding25.row199_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row199 Erdos132.IntegralProjection.Page08.model199 Erdos132.IntegralProjection.Page08.old199 Erdos132.IntegralAnchor.Page25.row199 Erdos132.NineQuartetCensus.Binding25.geometry199
    ⟨1,2,1512⟩ ⟨1,2,1512⟩ _ Erdos132.IntegralReference.Page08.row199_consistent (by decide)
    Erdos132.NineProjective.Page12.row199_checked Erdos132.IntegralProjection.Page08.row199_checked
    align Erdos132.NineQuartetCensus.Page25.row199 Erdos132.NineQuartetCensus.Binding25.labels199 geometry counts Erdos132.NineQuartetCensus.Page25.row199_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row199_three

end Erdos132.NineQuartetCensus.Physical25
