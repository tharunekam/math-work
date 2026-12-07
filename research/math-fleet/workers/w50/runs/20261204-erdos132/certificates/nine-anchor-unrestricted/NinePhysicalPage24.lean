import NineCoreRealization
import NineLowerPage24
import NineQuartetPage24
import IntegralBindingPage08

namespace Erdos132.NineQuartetCensus.Physical24
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row190_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db69a71a8d28cb28991d8d2248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row190.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower24.row190_checked
  have info : Erdos132.NineQuartetCensus.Binding24.geometry190.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry190.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry190.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding24.geometry190.circles=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry190.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry190.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding24.row190_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row190 Erdos132.IntegralProjection.Page08.model190 Erdos132.IntegralProjection.Page08.old190 Erdos132.IntegralAnchor.Page24.row190 Erdos132.NineQuartetCensus.Binding24.geometry190
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page08.row190_consistent (by decide)
    Erdos132.NineProjective.Page12.row190_checked Erdos132.IntegralProjection.Page08.row190_checked
    align Erdos132.NineQuartetCensus.Page24.row190 Erdos132.NineQuartetCensus.Binding24.labels190 geometry counts Erdos132.NineQuartetCensus.Page24.row190_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row190_three

theorem row191_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4523034d308b481b4189c61a248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row191.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower24.row191_checked
  have info : Erdos132.NineQuartetCensus.Binding24.geometry191.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry191.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry191.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding24.geometry191.circles=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry191.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry191.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding24.row191_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row191 Erdos132.IntegralProjection.Page08.model191 Erdos132.IntegralProjection.Page08.old191 Erdos132.IntegralAnchor.Page24.row191 Erdos132.NineQuartetCensus.Binding24.geometry191
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page08.row191_consistent (by decide)
    Erdos132.NineProjective.Page12.row191_checked Erdos132.IntegralProjection.Page08.row191_checked
    align Erdos132.NineQuartetCensus.Page24.row191 Erdos132.NineQuartetCensus.Binding24.labels191 geometry counts Erdos132.NineQuartetCensus.Page24.row191_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row191_three

theorem row192_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x271a800649280b1489b45a248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row192.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower24.row192_checked
  have info : Erdos132.NineQuartetCensus.Binding24.geometry192.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry192.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry192.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding24.geometry192.circles=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry192.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry192.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding24.row192_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row192 Erdos132.IntegralProjection.Page08.model192 Erdos132.IntegralProjection.Page08.old192 Erdos132.IntegralAnchor.Page24.row192 Erdos132.NineQuartetCensus.Binding24.geometry192
    ⟨1,2,60⟩ ⟨1,2,60⟩ _ Erdos132.IntegralReference.Page08.row192_consistent (by decide)
    Erdos132.NineProjective.Page12.row192_checked Erdos132.IntegralProjection.Page08.row192_checked
    align Erdos132.NineQuartetCensus.Page24.row192 Erdos132.NineQuartetCensus.Binding24.labels192 geometry counts Erdos132.NineQuartetCensus.Page24.row192_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row192_three

theorem row193_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xc381810b260acc31385a248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row193.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower24.row193_checked
  have info : Erdos132.NineQuartetCensus.Binding24.geometry193.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry193.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry193.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding24.geometry193.circles=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry193.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry193.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding24.row193_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row193 Erdos132.IntegralProjection.Page08.model193 Erdos132.IntegralProjection.Page08.old193 Erdos132.IntegralAnchor.Page24.row193 Erdos132.NineQuartetCensus.Binding24.geometry193
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page08.row193_consistent (by decide)
    Erdos132.NineProjective.Page12.row193_checked Erdos132.IntegralProjection.Page08.row193_checked
    align Erdos132.NineQuartetCensus.Page24.row193 Erdos132.NineQuartetCensus.Binding24.labels193 geometry counts Erdos132.NineQuartetCensus.Page24.row193_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row193_three

theorem row194_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x34d180090b9404a368c89a248 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page12.row194.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower24.row194_checked
  have info : Erdos132.NineQuartetCensus.Binding24.geometry194.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry194.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry194.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding24.geometry194.circles=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry194.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding24.geometry194.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding24.row194_checked
  exact realized_nine_core Erdos132.NineProjective.Page12.row194 Erdos132.IntegralProjection.Page08.model194 Erdos132.IntegralProjection.Page08.old194 Erdos132.IntegralAnchor.Page24.row194 Erdos132.NineQuartetCensus.Binding24.geometry194
    ⟨1,2,570⟩ ⟨1,2,570⟩ _ Erdos132.IntegralReference.Page08.row194_consistent (by decide)
    Erdos132.NineProjective.Page12.row194_checked Erdos132.IntegralProjection.Page08.row194_checked
    align Erdos132.NineQuartetCensus.Page24.row194 Erdos132.NineQuartetCensus.Binding24.labels194 geometry counts Erdos132.NineQuartetCensus.Page24.row194_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row194_three

end Erdos132.NineQuartetCensus.Physical24
