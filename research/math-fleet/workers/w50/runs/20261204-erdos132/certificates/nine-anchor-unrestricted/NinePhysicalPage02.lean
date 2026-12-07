import NineCoreRealization
import NineLowerPage02
import NineQuartetPage02
import IntegralBindingPage00

namespace Erdos132.NineQuartetCensus.Physical02
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row19_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xa4c5148d06504d169a041691040 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row19.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower02.row19_checked
  have info : Erdos132.NineQuartetCensus.Binding02.geometry19.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry19.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry19.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding02.geometry19.circles=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry19.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry19.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding02.row19_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row19 Erdos132.IntegralProjection.Page00.model19 Erdos132.IntegralProjection.Page00.old19 Erdos132.IntegralAnchor.Page02.row19 Erdos132.NineQuartetCensus.Binding02.geometry19
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page00.row19_consistent (by decide)
    Erdos132.NineProjective.Page01.row19_checked Erdos132.IntegralProjection.Page00.row19_checked
    align Erdos132.NineQuartetCensus.Page02.row19 Erdos132.NineQuartetCensus.Binding02.labels19 geometry counts Erdos132.NineQuartetCensus.Page02.row19_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row19_three

theorem row20_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4924d46d35134a08c08a58c2040 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row20.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower02.row20_checked
  have info : Erdos132.NineQuartetCensus.Binding02.geometry20.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry20.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry20.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding02.geometry20.circles=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry20.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry20.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding02.row20_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row20 Erdos132.IntegralProjection.Page00.model20 Erdos132.IntegralProjection.Page00.old20 Erdos132.IntegralAnchor.Page02.row20 Erdos132.NineQuartetCensus.Binding02.geometry20
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page00.row20_consistent (by decide)
    Erdos132.NineProjective.Page01.row20_checked Erdos132.IntegralProjection.Page00.row20_checked
    align Erdos132.NineQuartetCensus.Page02.row20 Erdos132.NineQuartetCensus.Binding02.labels20 geometry counts Erdos132.NineQuartetCensus.Page02.row20_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row20_three

theorem row21_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6e36dd71bb2029101021308a040 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row21.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower02.row21_checked
  have info : Erdos132.NineQuartetCensus.Binding02.geometry21.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry21.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry21.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding02.geometry21.circles=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry21.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry21.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding02.row21_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row21 Erdos132.IntegralProjection.Page00.model21 Erdos132.IntegralProjection.Page00.old21 Erdos132.IntegralAnchor.Page02.row21 Erdos132.NineQuartetCensus.Binding02.geometry21
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page00.row21_consistent (by decide)
    Erdos132.NineProjective.Page01.row21_checked Erdos132.IntegralProjection.Page00.row21_checked
    align Erdos132.NineQuartetCensus.Page02.row21 Erdos132.NineQuartetCensus.Binding02.labels21 geometry counts Erdos132.NineQuartetCensus.Page02.row21_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row21_three

theorem row22_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb5d56d4d1adaa5b8ca2a831a040 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row22.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower02.row22_checked
  have info : Erdos132.NineQuartetCensus.Binding02.geometry22.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry22.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry22.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding02.geometry22.circles=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry22.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry22.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding02.row22_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row22 Erdos132.IntegralProjection.Page00.model22 Erdos132.IntegralProjection.Page00.old22 Erdos132.IntegralAnchor.Page02.row22 Erdos132.NineQuartetCensus.Binding02.geometry22
    ⟨1,2,16380⟩ ⟨1,2,16380⟩ _ Erdos132.IntegralReference.Page00.row22_consistent (by decide)
    Erdos132.NineProjective.Page01.row22_checked Erdos132.IntegralProjection.Page00.row22_checked
    align Erdos132.NineQuartetCensus.Page02.row22 Erdos132.NineQuartetCensus.Binding02.labels22 geometry counts Erdos132.NineQuartetCensus.Page02.row22_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row22_three

theorem row24_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8a44a82050610c900960a240240 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page01.row24.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower02.row24_checked
  have info : Erdos132.NineQuartetCensus.Binding02.geometry24.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry24.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry24.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding02.geometry24.circles=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry24.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding02.geometry24.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding02.row24_checked
  exact realized_nine_core Erdos132.NineProjective.Page01.row24 Erdos132.IntegralProjection.Page00.model24 Erdos132.IntegralProjection.Page00.old24 Erdos132.IntegralAnchor.Page02.row24 Erdos132.NineQuartetCensus.Binding02.geometry24
    ⟨1,3,30⟩ ⟨1,3,30⟩ _ Erdos132.IntegralReference.Page00.row24_consistent (by decide)
    Erdos132.NineProjective.Page01.row24_checked Erdos132.IntegralProjection.Page00.row24_checked
    align Erdos132.NineQuartetCensus.Page02.row24 Erdos132.NineQuartetCensus.Binding02.labels24 geometry counts Erdos132.NineQuartetCensus.Page02.row24_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row24_three

end Erdos132.NineQuartetCensus.Physical02
