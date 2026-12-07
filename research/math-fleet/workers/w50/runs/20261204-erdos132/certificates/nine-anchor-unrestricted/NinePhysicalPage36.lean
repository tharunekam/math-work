import NineCoreRealization
import NineLowerPage36
import NineQuartetPage36
import IntegralBindingPage12

namespace Erdos132.NineQuartetCensus.Physical36
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row265_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x12d8096d14c94d10d140a4d1088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row265.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower36.row265_checked
  have info : Erdos132.NineQuartetCensus.Binding36.geometry265.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry265.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry265.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding36.geometry265.circles=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry265.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry265.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding36.row265_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row265 Erdos132.IntegralProjection.Page12.model265 Erdos132.IntegralProjection.Page12.old265 Erdos132.IntegralAnchor.Page36.row265 Erdos132.NineQuartetCensus.Binding36.geometry265
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page12.row265_consistent (by decide)
    Erdos132.NineProjective.Page18.row265_checked Erdos132.IntegralProjection.Page12.row265_checked
    align Erdos132.NineQuartetCensus.Page36.row265 Erdos132.NineQuartetCensus.Binding36.labels265 geometry counts Erdos132.NineQuartetCensus.Page36.row265_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row265_three

theorem row266_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db418ae020868c60c69a419088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row266.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower36.row266_checked
  have info : Erdos132.NineQuartetCensus.Binding36.geometry266.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry266.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry266.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding36.geometry266.circles=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry266.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry266.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding36.row266_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row266 Erdos132.IntegralProjection.Page12.model266 Erdos132.IntegralProjection.Page12.old266 Erdos132.IntegralAnchor.Page36.row266 Erdos132.NineQuartetCensus.Binding36.geometry266
    ⟨1,2,180⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page12.row266_consistent (by decide)
    Erdos132.NineProjective.Page18.row266_checked Erdos132.IntegralProjection.Page12.row266_checked
    align Erdos132.NineQuartetCensus.Page36.row266 Erdos132.NineQuartetCensus.Binding36.labels266 geometry counts Erdos132.NineQuartetCensus.Page36.row266_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row266_three

theorem row269_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4db6ba6d64b9490ec20a919088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row269.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower36.row269_checked
  have info : Erdos132.NineQuartetCensus.Binding36.geometry269.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry269.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry269.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding36.geometry269.circles=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry269.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry269.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding36.row269_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row269 Erdos132.IntegralProjection.Page12.model269 Erdos132.IntegralProjection.Page12.old269 Erdos132.IntegralAnchor.Page36.row269 Erdos132.NineQuartetCensus.Binding36.geometry269
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page12.row269_consistent (by decide)
    Erdos132.NineProjective.Page18.row269_checked Erdos132.IntegralProjection.Page12.row269_checked
    align Erdos132.NineQuartetCensus.Page36.row269 Erdos132.NineQuartetCensus.Binding36.labels269 geometry counts Erdos132.NineQuartetCensus.Page36.row269_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row269_three

theorem row270_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6c34e38c369b7048e33646d2088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row270.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower36.row270_checked
  have info : Erdos132.NineQuartetCensus.Binding36.geometry270.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry270.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry270.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding36.geometry270.circles=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry270.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry270.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding36.row270_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row270 Erdos132.IntegralProjection.Page12.model270 Erdos132.IntegralProjection.Page12.old270 Erdos132.IntegralAnchor.Page36.row270 Erdos132.NineQuartetCensus.Binding36.geometry270
    ⟨1,2,6⟩ ⟨1,2,6⟩ _ Erdos132.IntegralReference.Page12.row270_consistent (by decide)
    Erdos132.NineProjective.Page18.row270_checked Erdos132.IntegralProjection.Page12.row270_checked
    align Erdos132.NineQuartetCensus.Page36.row270 Erdos132.NineQuartetCensus.Binding36.labels270 geometry counts Erdos132.NineQuartetCensus.Page36.row270_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row270_three

theorem row272_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2c565a9d5256a562b71a088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page18.row272.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower36.row272_checked
  have info : Erdos132.NineQuartetCensus.Binding36.geometry272.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry272.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry272.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding36.geometry272.circles=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry272.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding36.geometry272.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding36.row272_checked
  exact realized_nine_core Erdos132.NineProjective.Page18.row272 Erdos132.IntegralProjection.Page12.model272 Erdos132.IntegralProjection.Page12.old272 Erdos132.IntegralAnchor.Page36.row272 Erdos132.NineQuartetCensus.Binding36.geometry272
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page12.row272_consistent (by decide)
    Erdos132.NineProjective.Page18.row272_checked Erdos132.IntegralProjection.Page12.row272_checked
    align Erdos132.NineQuartetCensus.Page36.row272 Erdos132.NineQuartetCensus.Binding36.labels272 geometry counts Erdos132.NineQuartetCensus.Page36.row272_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row272_three

end Erdos132.NineQuartetCensus.Physical36
