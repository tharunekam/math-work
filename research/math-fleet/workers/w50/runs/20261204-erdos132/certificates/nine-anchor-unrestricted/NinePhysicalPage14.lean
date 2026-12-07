import NineCoreRealization
import NineLowerPage14
import NineQuartetPage14
import IntegralBindingPage04

namespace Erdos132.NineQuartetCensus.Physical14
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row125_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9048a296404592d40091a11a008 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row125.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower14.row125_checked
  have info : Erdos132.NineQuartetCensus.Binding14.geometry125.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry125.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry125.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding14.geometry125.circles=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry125.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry125.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding14.row125_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row125 Erdos132.IntegralProjection.Page04.model125 Erdos132.IntegralProjection.Page04.old125 Erdos132.IntegralAnchor.Page14.row125 Erdos132.NineQuartetCensus.Binding14.geometry125
    ⟨1,2,24⟩ ⟨1,2,24⟩ _ Erdos132.IntegralReference.Page04.row125_consistent (by decide)
    Erdos132.NineProjective.Page07.row125_checked Erdos132.IntegralProjection.Page04.row125_checked
    align Erdos132.NineQuartetCensus.Page14.row125 Erdos132.NineQuartetCensus.Binding14.labels125 geometry counts Erdos132.NineQuartetCensus.Page14.row125_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row125_three

theorem row127_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4db2d922a5455186b9004d0208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row127.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower14.row127_checked
  have info : Erdos132.NineQuartetCensus.Binding14.geometry127.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry127.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry127.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding14.geometry127.circles=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry127.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry127.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding14.row127_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row127 Erdos132.IntegralProjection.Page04.model127 Erdos132.IntegralProjection.Page04.old127 Erdos132.IntegralAnchor.Page14.row127 Erdos132.NineQuartetCensus.Binding14.geometry127
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page04.row127_consistent (by decide)
    Erdos132.NineProjective.Page07.row127_checked Erdos132.IntegralProjection.Page04.row127_checked
    align Erdos132.NineQuartetCensus.Page14.row127 Erdos132.NineQuartetCensus.Binding14.labels127 geometry counts Erdos132.NineQuartetCensus.Page14.row127_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row127_three

theorem row128_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6e36dd71bb21090248283282208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row128.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower14.row128_checked
  have info : Erdos132.NineQuartetCensus.Binding14.geometry128.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry128.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry128.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding14.geometry128.circles=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry128.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry128.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding14.row128_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row128 Erdos132.IntegralProjection.Page04.model128 Erdos132.IntegralProjection.Page04.old128 Erdos132.IntegralAnchor.Page14.row128 Erdos132.NineQuartetCensus.Binding14.geometry128
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page04.row128_consistent (by decide)
    Erdos132.NineProjective.Page07.row128_checked Erdos132.IntegralProjection.Page04.row128_checked
    align Erdos132.NineQuartetCensus.Page14.row128 Erdos132.NineQuartetCensus.Binding14.labels128 geometry counts Erdos132.NineQuartetCensus.Page14.row128_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row128_three

theorem row129_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6e36dd71bb21441448283282208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row129.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower14.row129_checked
  have info : Erdos132.NineQuartetCensus.Binding14.geometry129.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry129.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry129.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding14.geometry129.circles=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry129.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry129.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding14.row129_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row129 Erdos132.IntegralProjection.Page04.model129 Erdos132.IntegralProjection.Page04.old129 Erdos132.IntegralAnchor.Page14.row129 Erdos132.NineQuartetCensus.Binding14.geometry129
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page04.row129_consistent (by decide)
    Erdos132.NineProjective.Page07.row129_checked Erdos132.IntegralProjection.Page04.row129_checked
    align Erdos132.NineQuartetCensus.Page14.row129 Erdos132.NineQuartetCensus.Binding14.labels129 geometry counts Erdos132.NineQuartetCensus.Page14.row129_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row129_three

theorem row130_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x2494d16d121260a85a203682208 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page07.row130.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower14.row130_checked
  have info : Erdos132.NineQuartetCensus.Binding14.geometry130.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry130.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry130.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding14.geometry130.circles=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry130.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding14.geometry130.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding14.row130_checked
  exact realized_nine_core Erdos132.NineProjective.Page07.row130 Erdos132.IntegralProjection.Page04.model130 Erdos132.IntegralProjection.Page04.old130 Erdos132.IntegralAnchor.Page14.row130 Erdos132.NineQuartetCensus.Binding14.geometry130
    ⟨1,2,180⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page04.row130_consistent (by decide)
    Erdos132.NineProjective.Page07.row130_checked Erdos132.IntegralProjection.Page04.row130_checked
    align Erdos132.NineQuartetCensus.Page14.row130 Erdos132.NineQuartetCensus.Binding14.labels130 geometry counts Erdos132.NineQuartetCensus.Page14.row130_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row130_three

end Erdos132.NineQuartetCensus.Physical14
