import NineCoreRealization
import NineLowerPage54
import NineQuartetPage54
import IntegralBindingPage18

namespace Erdos132.NineQuartetCensus.Physical54
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row386_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9248e382311b41401c4ea11b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row386.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower54.row386_checked
  have info : Erdos132.NineQuartetCensus.Binding54.geometry386.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry386.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry386.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding54.geometry386.circles=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry386.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry386.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding54.row386_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row386 Erdos132.IntegralProjection.Page18.model386 Erdos132.IntegralProjection.Page18.old386 Erdos132.IntegralAnchor.Page54.row386 Erdos132.NineQuartetCensus.Binding54.geometry386
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page18.row386_consistent (by decide)
    Erdos132.NineProjective.Page27.row386_checked Erdos132.IntegralProjection.Page18.row386_checked
    align Erdos132.NineQuartetCensus.Page54.row386 Erdos132.NineQuartetCensus.Binding54.labels386 geometry counts Erdos132.NineQuartetCensus.Page54.row386_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row386_three

theorem row387_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4d2a9589a513893694b1a71b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row387.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower54.row387_checked
  have info : Erdos132.NineQuartetCensus.Binding54.geometry387.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry387.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry387.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding54.geometry387.circles=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry387.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry387.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding54.row387_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row387 Erdos132.IntegralProjection.Page18.model387 Erdos132.IntegralProjection.Page18.old387 Erdos132.IntegralAnchor.Page54.row387 Erdos132.NineQuartetCensus.Binding54.geometry387
    ⟨1,2,72⟩ ⟨1,2,72⟩ _ Erdos132.IntegralReference.Page18.row387_consistent (by decide)
    Erdos132.NineProjective.Page27.row387_checked Erdos132.IntegralProjection.Page18.row387_checked
    align Erdos132.NineQuartetCensus.Page54.row387 Erdos132.NineQuartetCensus.Binding54.labels387 geometry counts Erdos132.NineQuartetCensus.Page54.row387_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row387_three

theorem row388_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6924ea5548945138aab5ab1b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row388.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower54.row388_checked
  have info : Erdos132.NineQuartetCensus.Binding54.geometry388.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry388.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry388.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding54.geometry388.circles=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry388.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry388.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding54.row388_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row388 Erdos132.IntegralProjection.Page18.model388 Erdos132.IntegralProjection.Page18.old388 Erdos132.IntegralAnchor.Page54.row388 Erdos132.NineQuartetCensus.Binding54.geometry388
    ⟨1,2,12⟩ ⟨1,2,12⟩ _ Erdos132.IntegralReference.Page18.row388_consistent (by decide)
    Erdos132.NineProjective.Page27.row388_checked Erdos132.IntegralProjection.Page18.row388_checked
    align Erdos132.NineQuartetCensus.Page54.row388 Erdos132.NineQuartetCensus.Binding54.labels388 geometry counts Erdos132.NineQuartetCensus.Page54.row388_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row388_three

theorem row389_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9240e3b2196b9444c496bb1b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row389.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower54.row389_checked
  have info : Erdos132.NineQuartetCensus.Binding54.geometry389.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry389.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry389.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding54.geometry389.circles=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry389.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry389.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding54.row389_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row389 Erdos132.IntegralProjection.Page18.model389 Erdos132.IntegralProjection.Page18.old389 Erdos132.IntegralAnchor.Page54.row389 Erdos132.NineQuartetCensus.Binding54.geometry389
    ⟨1,2,6864⟩ ⟨1,2,6864⟩ _ Erdos132.IntegralReference.Page18.row389_consistent (by decide)
    Erdos132.NineProjective.Page27.row389_checked Erdos132.IntegralProjection.Page18.row389_checked
    align Erdos132.NineQuartetCensus.Page54.row389 Erdos132.NineQuartetCensus.Binding54.labels389 geometry counts Erdos132.NineQuartetCensus.Page54.row389_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row389_three

theorem row390_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xaedb6c0e5ad56250c294c023488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page27.row390.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower54.row390_checked
  have info : Erdos132.NineQuartetCensus.Binding54.geometry390.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry390.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry390.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding54.geometry390.circles=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry390.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding54.geometry390.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding54.row390_checked
  exact realized_nine_core Erdos132.NineProjective.Page27.row390 Erdos132.IntegralProjection.Page18.model390 Erdos132.IntegralProjection.Page18.old390 Erdos132.IntegralAnchor.Page54.row390 Erdos132.NineQuartetCensus.Binding54.geometry390
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page18.row390_consistent (by decide)
    Erdos132.NineProjective.Page27.row390_checked Erdos132.IntegralProjection.Page18.row390_checked
    align Erdos132.NineQuartetCensus.Page54.row390 Erdos132.NineQuartetCensus.Binding54.labels390 geometry counts Erdos132.NineQuartetCensus.Page54.row390_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row390_three

end Erdos132.NineQuartetCensus.Physical54
