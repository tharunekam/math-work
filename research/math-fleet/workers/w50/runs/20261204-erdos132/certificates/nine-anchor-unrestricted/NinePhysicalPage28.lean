import NineCoreRealization
import NineLowerPage28
import NineQuartetPage28
import IntegralBindingPage09

namespace Erdos132.NineQuartetCensus.Physical28
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row211_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9250c57036c30c32922406c2448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row211.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower28.row211_checked
  have info : Erdos132.NineQuartetCensus.Binding28.geometry211.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry211.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry211.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding28.geometry211.circles=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry211.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry211.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding28.row211_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row211 Erdos132.IntegralProjection.Page09.model211 Erdos132.IntegralProjection.Page09.old211 Erdos132.IntegralAnchor.Page28.row211 Erdos132.NineQuartetCensus.Binding28.geometry211
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page09.row211_consistent (by decide)
    Erdos132.NineProjective.Page14.row211_checked Erdos132.IntegralProjection.Page09.row211_checked
    align Erdos132.NineQuartetCensus.Page28.row211 Erdos132.NineQuartetCensus.Binding28.labels211 geometry counts Erdos132.NineQuartetCensus.Page28.row211_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row211_three

theorem row214_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6d36db89a51a8d928b8628ca448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row214.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower28.row214_checked
  have info : Erdos132.NineQuartetCensus.Binding28.geometry214.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry214.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry214.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding28.geometry214.circles=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry214.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry214.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding28.row214_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row214 Erdos132.IntegralProjection.Page09.model214 Erdos132.IntegralProjection.Page09.old214 Erdos132.IntegralAnchor.Page28.row214 Erdos132.NineQuartetCensus.Binding28.geometry214
    ⟨1,2,900⟩ ⟨1,2,900⟩ _ Erdos132.IntegralReference.Page09.row214_consistent (by decide)
    Erdos132.NineProjective.Page14.row214_checked Erdos132.IntegralProjection.Page09.row214_checked
    align Erdos132.NineQuartetCensus.Page28.row214 Erdos132.NineQuartetCensus.Binding28.labels214 geometry counts Erdos132.NineQuartetCensus.Page28.row214_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row214_three

theorem row215_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d0ad4aab42a0d219a5405a448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row215.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower28.row215_checked
  have info : Erdos132.NineQuartetCensus.Binding28.geometry215.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry215.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry215.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding28.geometry215.circles=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry215.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry215.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding28.row215_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row215 Erdos132.IntegralProjection.Page09.model215 Erdos132.IntegralProjection.Page09.old215 Erdos132.IntegralAnchor.Page28.row215 Erdos132.NineQuartetCensus.Binding28.geometry215
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page09.row215_consistent (by decide)
    Erdos132.NineProjective.Page14.row215_checked Erdos132.IntegralProjection.Page09.row215_checked
    align Erdos132.NineQuartetCensus.Page28.row215 Erdos132.NineQuartetCensus.Binding28.labels215 geometry counts Erdos132.NineQuartetCensus.Page28.row215_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row215_three

theorem row218_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6c30db09b42b4e82806e42da448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row218.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower28.row218_checked
  have info : Erdos132.NineQuartetCensus.Binding28.geometry218.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry218.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry218.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding28.geometry218.circles=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry218.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry218.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding28.row218_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row218 Erdos132.IntegralProjection.Page09.model218 Erdos132.IntegralProjection.Page09.old218 Erdos132.IntegralAnchor.Page28.row218 Erdos132.NineQuartetCensus.Binding28.geometry218
    ⟨1,2,198⟩ ⟨1,2,198⟩ _ Erdos132.IntegralReference.Page09.row218_consistent (by decide)
    Erdos132.NineProjective.Page14.row218_checked Erdos132.IntegralProjection.Page09.row218_checked
    align Erdos132.NineQuartetCensus.Page28.row218 Erdos132.NineQuartetCensus.Binding28.labels218 geometry counts Erdos132.NineQuartetCensus.Page28.row218_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row218_three

theorem row220_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4da28a4d0191582cc6ab8da448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page14.row220.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower28.row220_checked
  have info : Erdos132.NineQuartetCensus.Binding28.geometry220.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry220.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry220.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding28.geometry220.circles=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry220.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding28.geometry220.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding28.row220_checked
  exact realized_nine_core Erdos132.NineProjective.Page14.row220 Erdos132.IntegralProjection.Page09.model220 Erdos132.IntegralProjection.Page09.old220 Erdos132.IntegralAnchor.Page28.row220 Erdos132.NineQuartetCensus.Binding28.geometry220
    ⟨1,2,5040⟩ ⟨1,2,5040⟩ _ Erdos132.IntegralReference.Page09.row220_consistent (by decide)
    Erdos132.NineProjective.Page14.row220_checked Erdos132.IntegralProjection.Page09.row220_checked
    align Erdos132.NineQuartetCensus.Page28.row220 Erdos132.NineQuartetCensus.Binding28.labels220 geometry counts Erdos132.NineQuartetCensus.Page28.row220_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row220_three

end Erdos132.NineQuartetCensus.Physical28
