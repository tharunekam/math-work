import NineCoreRealization
import NineLowerPage52
import NineQuartetPage52
import IntegralBindingPage17

namespace Erdos132.NineQuartetCensus.Physical52
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row371_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xd440d0024506630c328c40b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row371.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower52.row371_checked
  have info : Erdos132.NineQuartetCensus.Binding52.geometry371.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry371.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry371.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding52.geometry371.circles=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry371.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry371.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding52.row371_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row371 Erdos132.IntegralProjection.Page17.model371 Erdos132.IntegralProjection.Page17.old371 Erdos132.IntegralAnchor.Page52.row371 Erdos132.NineQuartetCensus.Binding52.geometry371
    ⟨1,2,4080⟩ ⟨1,2,4080⟩ _ Erdos132.IntegralReference.Page17.row371_consistent (by decide)
    Erdos132.NineProjective.Page26.row371_checked Erdos132.IntegralProjection.Page17.row371_checked
    align Erdos132.NineQuartetCensus.Page52.row371 Erdos132.NineQuartetCensus.Binding52.labels371 geometry counts Erdos132.NineQuartetCensus.Page52.row371_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row371_three

theorem row372_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6bb6d66961866844311a80b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row372.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower52.row372_checked
  have info : Erdos132.NineQuartetCensus.Binding52.geometry372.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry372.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry372.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding52.geometry372.circles=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry372.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry372.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding52.row372_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row372 Erdos132.IntegralProjection.Page17.model372 Erdos132.IntegralProjection.Page17.old372 Erdos132.IntegralAnchor.Page52.row372 Erdos132.NineQuartetCensus.Binding52.geometry372
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page17.row372_consistent (by decide)
    Erdos132.NineProjective.Page26.row372_checked Erdos132.IntegralProjection.Page17.row372_checked
    align Erdos132.NineQuartetCensus.Page52.row372 Erdos132.NineQuartetCensus.Binding52.labels372 geometry counts Erdos132.NineQuartetCensus.Page52.row372_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row372_three

theorem row373_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x92486110c81404c40c4e208b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row373.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower52.row373_checked
  have info : Erdos132.NineQuartetCensus.Binding52.geometry373.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry373.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry373.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding52.geometry373.circles=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry373.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry373.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding52.row373_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row373 Erdos132.IntegralProjection.Page17.model373 Erdos132.IntegralProjection.Page17.old373 Erdos132.IntegralAnchor.Page52.row373 Erdos132.NineQuartetCensus.Binding52.geometry373
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page17.row373_consistent (by decide)
    Erdos132.NineProjective.Page26.row373_checked Erdos132.IntegralProjection.Page17.row373_checked
    align Erdos132.NineQuartetCensus.Page52.row373 Erdos132.NineQuartetCensus.Binding52.labels373 geometry counts Erdos132.NineQuartetCensus.Page52.row373_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row373_three

theorem row375_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x121619000690124a632994cb488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row375.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower52.row375_checked
  have info : Erdos132.NineQuartetCensus.Binding52.geometry375.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry375.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry375.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding52.geometry375.circles=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry375.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry375.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding52.row375_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row375 Erdos132.IntegralProjection.Page17.model375 Erdos132.IntegralProjection.Page17.old375 Erdos132.IntegralAnchor.Page52.row375 Erdos132.NineQuartetCensus.Binding52.geometry375
    ⟨1,2,6300⟩ ⟨1,2,6300⟩ _ Erdos132.IntegralReference.Page17.row375_consistent (by decide)
    Erdos132.NineProjective.Page26.row375_checked Erdos132.IntegralProjection.Page17.row375_checked
    align Erdos132.NineQuartetCensus.Page52.row375 Erdos132.NineQuartetCensus.Binding52.labels375 geometry counts Erdos132.NineQuartetCensus.Page52.row375_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row375_three

theorem row376_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb45a69a0d810a4ca6541c90b488 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page26.row376.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower52.row376_checked
  have info : Erdos132.NineQuartetCensus.Binding52.geometry376.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry376.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry376.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding52.geometry376.circles=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry376.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding52.geometry376.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding52.row376_checked
  exact realized_nine_core Erdos132.NineProjective.Page26.row376 Erdos132.IntegralProjection.Page17.model376 Erdos132.IntegralProjection.Page17.old376 Erdos132.IntegralAnchor.Page52.row376 Erdos132.NineQuartetCensus.Binding52.geometry376
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page17.row376_consistent (by decide)
    Erdos132.NineProjective.Page26.row376_checked Erdos132.IntegralProjection.Page17.row376_checked
    align Erdos132.NineQuartetCensus.Page52.row376 Erdos132.NineQuartetCensus.Binding52.labels376 geometry counts Erdos132.NineQuartetCensus.Page52.row376_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row376_three

end Erdos132.NineQuartetCensus.Physical52
