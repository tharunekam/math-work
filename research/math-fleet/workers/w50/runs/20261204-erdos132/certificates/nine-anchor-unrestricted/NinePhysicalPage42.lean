import NineCoreRealization
import NineLowerPage42
import NineQuartetPage42
import IntegralBindingPage14

namespace Erdos132.NineQuartetCensus.Physical42
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row302_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8110d0062a18253719b22691288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row302.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower42.row302_checked
  have info : Erdos132.NineQuartetCensus.Binding42.geometry302.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry302.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry302.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding42.geometry302.circles=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry302.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry302.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding42.row302_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row302 Erdos132.IntegralProjection.Page14.model302 Erdos132.IntegralProjection.Page14.old302 Erdos132.IntegralAnchor.Page42.row302 Erdos132.NineQuartetCensus.Binding42.geometry302
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page14.row302_consistent (by decide)
    Erdos132.NineProjective.Page21.row302_checked Erdos132.IntegralProjection.Page14.row302_checked
    align Erdos132.NineQuartetCensus.Page42.row302 Erdos132.NineQuartetCensus.Binding42.labels302 geometry counts Erdos132.NineQuartetCensus.Page42.row302_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row302_three

theorem row303_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6db6930da60b09161a4cc099288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row303.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower42.row303_checked
  have info : Erdos132.NineQuartetCensus.Binding42.geometry303.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry303.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry303.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding42.geometry303.circles=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry303.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry303.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding42.row303_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row303 Erdos132.IntegralProjection.Page14.model303 Erdos132.IntegralProjection.Page14.old303 Erdos132.IntegralAnchor.Page42.row303 Erdos132.NineQuartetCensus.Binding42.geometry303
    ⟨1,2,7560⟩ ⟨1,2,1080⟩ _ Erdos132.IntegralReference.Page14.row303_consistent (by decide)
    Erdos132.NineProjective.Page21.row303_checked Erdos132.IntegralProjection.Page14.row303_checked
    align Erdos132.NineQuartetCensus.Page42.row303 Erdos132.NineQuartetCensus.Binding42.labels303 geometry counts Erdos132.NineQuartetCensus.Page42.row303_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row303_three

theorem row305_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49a8928da863291ae18ad8d9288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row305.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower42.row305_checked
  have info : Erdos132.NineQuartetCensus.Binding42.geometry305.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry305.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry305.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding42.geometry305.circles=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry305.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry305.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding42.row305_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row305 Erdos132.IntegralProjection.Page14.model305 Erdos132.IntegralProjection.Page14.old305 Erdos132.IntegralAnchor.Page42.row305 Erdos132.NineQuartetCensus.Binding42.geometry305
    ⟨1,2,4860⟩ ⟨1,2,4860⟩ _ Erdos132.IntegralReference.Page14.row305_consistent (by decide)
    Erdos132.NineProjective.Page21.row305_checked Erdos132.IntegralProjection.Page14.row305_checked
    align Erdos132.NineQuartetCensus.Page42.row305 Erdos132.NineQuartetCensus.Binding42.labels305 geometry counts Erdos132.NineQuartetCensus.Page42.row305_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row305_three

theorem row306_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x964323b24aeb90cacc963919288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row306.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower42.row306_checked
  have info : Erdos132.NineQuartetCensus.Binding42.geometry306.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry306.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry306.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding42.geometry306.circles=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry306.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry306.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding42.row306_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row306 Erdos132.IntegralProjection.Page14.model306 Erdos132.IntegralProjection.Page14.old306 Erdos132.IntegralAnchor.Page42.row306 Erdos132.NineQuartetCensus.Binding42.geometry306
    ⟨1,2,72⟩ ⟨1,2,72⟩ _ Erdos132.IntegralReference.Page14.row306_consistent (by decide)
    Erdos132.NineProjective.Page21.row306_checked Erdos132.IntegralProjection.Page14.row306_checked
    align Erdos132.NineQuartetCensus.Page42.row306 Erdos132.NineQuartetCensus.Binding42.labels306 geometry counts Erdos132.NineQuartetCensus.Page42.row306_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row306_three

theorem row307_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6daeb55da82741ad0b4c0c2288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page21.row307.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower42.row307_checked
  have info : Erdos132.NineQuartetCensus.Binding42.geometry307.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry307.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry307.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding42.geometry307.circles=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry307.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding42.geometry307.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding42.row307_checked
  exact realized_nine_core Erdos132.NineProjective.Page21.row307 Erdos132.IntegralProjection.Page14.model307 Erdos132.IntegralProjection.Page14.old307 Erdos132.IntegralAnchor.Page42.row307 Erdos132.NineQuartetCensus.Binding42.geometry307
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page14.row307_consistent (by decide)
    Erdos132.NineProjective.Page21.row307_checked Erdos132.IntegralProjection.Page14.row307_checked
    align Erdos132.NineQuartetCensus.Page42.row307 Erdos132.NineQuartetCensus.Binding42.labels307 geometry counts Erdos132.NineQuartetCensus.Page42.row307_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row307_three

end Erdos132.NineQuartetCensus.Physical42
