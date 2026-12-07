import NineCoreRealization
import NineLowerPage23
import NineQuartetPage23
import IntegralBindingPage07

namespace Erdos132.NineQuartetCensus.Physical23
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row184_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90c8209428c888b209480401248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row184.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower23.row184_checked
  have info : Erdos132.NineQuartetCensus.Binding23.geometry184.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry184.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry184.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding23.geometry184.circles=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry184.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry184.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding23.row184_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row184 Erdos132.IntegralProjection.Page07.model184 Erdos132.IntegralProjection.Page07.old184 Erdos132.IntegralAnchor.Page23.row184 Erdos132.NineQuartetCensus.Binding23.geometry184
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page07.row184_consistent (by decide)
    Erdos132.NineProjective.Page11.row184_checked Erdos132.IntegralProjection.Page07.row184_checked
    align Erdos132.NineQuartetCensus.Page23.row184 Erdos132.NineQuartetCensus.Binding23.labels184 geometry counts Erdos132.NineQuartetCensus.Page23.row184_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row184_three

theorem row185_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6cb0db1435084cc30049b401248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row185.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower23.row185_checked
  have info : Erdos132.NineQuartetCensus.Binding23.geometry185.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry185.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry185.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding23.geometry185.circles=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry185.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry185.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding23.row185_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row185 Erdos132.IntegralProjection.Page07.model185 Erdos132.IntegralProjection.Page07.old185 Erdos132.IntegralAnchor.Page23.row185 Erdos132.NineQuartetCensus.Binding23.geometry185
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page07.row185_consistent (by decide)
    Erdos132.NineProjective.Page11.row185_checked Erdos132.IntegralProjection.Page07.row185_checked
    align Erdos132.NineQuartetCensus.Page23.row185 Erdos132.NineQuartetCensus.Binding23.labels185 geometry counts Erdos132.NineQuartetCensus.Page23.row185_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row185_three

theorem row186_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6236986435620e128901a081248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row186.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower23.row186_checked
  have info : Erdos132.NineQuartetCensus.Binding23.geometry186.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry186.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry186.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding23.geometry186.circles=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry186.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry186.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding23.row186_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row186 Erdos132.IntegralProjection.Page07.model186 Erdos132.IntegralProjection.Page07.old186 Erdos132.IntegralAnchor.Page23.row186 Erdos132.NineQuartetCensus.Binding23.geometry186
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page07.row186_consistent (by decide)
    Erdos132.NineProjective.Page11.row186_checked Erdos132.IntegralProjection.Page07.row186_checked
    align Erdos132.NineQuartetCensus.Page23.row186 Erdos132.NineQuartetCensus.Binding23.labels186 geometry counts Erdos132.NineQuartetCensus.Page23.row186_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row186_three

theorem row187_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x10600690242201a832d4691248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row187.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower23.row187_checked
  have info : Erdos132.NineQuartetCensus.Binding23.geometry187.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry187.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry187.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding23.geometry187.circles=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry187.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry187.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding23.row187_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row187 Erdos132.IntegralProjection.Page07.model187 Erdos132.IntegralProjection.Page07.old187 Erdos132.IntegralAnchor.Page23.row187 Erdos132.NineQuartetCensus.Binding23.geometry187
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page07.row187_consistent (by decide)
    Erdos132.NineProjective.Page11.row187_checked Erdos132.IntegralProjection.Page07.row187_checked
    align Erdos132.NineQuartetCensus.Page23.row187 Erdos132.NineQuartetCensus.Binding23.labels187 geometry counts Erdos132.NineQuartetCensus.Page23.row187_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row187_three

theorem row189_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db69a61a0d20cb2117540d2248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page11.row189.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower23.row189_checked
  have info : Erdos132.NineQuartetCensus.Binding23.geometry189.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry189.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry189.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding23.geometry189.circles=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry189.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding23.geometry189.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding23.row189_checked
  exact realized_nine_core Erdos132.NineProjective.Page11.row189 Erdos132.IntegralProjection.Page07.model189 Erdos132.IntegralProjection.Page07.old189 Erdos132.IntegralAnchor.Page23.row189 Erdos132.NineQuartetCensus.Binding23.geometry189
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page07.row189_consistent (by decide)
    Erdos132.NineProjective.Page11.row189_checked Erdos132.IntegralProjection.Page07.row189_checked
    align Erdos132.NineQuartetCensus.Page23.row189 Erdos132.NineQuartetCensus.Binding23.labels189 geometry counts Erdos132.NineQuartetCensus.Page23.row189_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row189_three

end Erdos132.NineQuartetCensus.Physical23
