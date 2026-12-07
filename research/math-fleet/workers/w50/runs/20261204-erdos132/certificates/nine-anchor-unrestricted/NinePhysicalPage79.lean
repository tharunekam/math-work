import NineCoreRealization
import NineLowerPage79
import NineQuartetPage79
import IntegralBindingPage26

namespace Erdos132.NineQuartetCensus.Physical79
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row544_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49215042a048a5134112a20c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row544.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower79.row544_checked
  have info : Erdos132.NineQuartetCensus.Binding79.geometry544.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry544.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry544.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding79.geometry544.circles=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry544.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry544.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding79.row544_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row544 Erdos132.IntegralProjection.Page26.model544 Erdos132.IntegralProjection.Page26.old544 Erdos132.IntegralAnchor.Page79.row544 Erdos132.NineQuartetCensus.Binding79.geometry544
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page26.row544_consistent (by decide)
    Erdos132.NineProjective.Page39.row544_checked Erdos132.IntegralProjection.Page26.row544_checked
    align Erdos132.NineQuartetCensus.Page79.row544 Erdos132.NineQuartetCensus.Binding79.labels544 geometry counts Erdos132.NineQuartetCensus.Page79.row544_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row544_three

theorem row545_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da69a29148a4b70369560c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row545.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower79.row545_checked
  have info : Erdos132.NineQuartetCensus.Binding79.geometry545.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry545.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry545.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding79.geometry545.circles=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry545.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry545.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding79.row545_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row545 Erdos132.IntegralProjection.Page26.model545 Erdos132.IntegralProjection.Page26.old545 Erdos132.IntegralAnchor.Page79.row545 Erdos132.NineQuartetCensus.Binding79.geometry545
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page26.row545_consistent (by decide)
    Erdos132.NineProjective.Page39.row545_checked Erdos132.IntegralProjection.Page26.row545_checked
    align Erdos132.NineQuartetCensus.Page79.row545 Erdos132.NineQuartetCensus.Binding79.labels545 geometry counts Erdos132.NineQuartetCensus.Page79.row545_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row545_three

theorem row547_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6da28a69028a6c84582480c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row547.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower79.row547_checked
  have info : Erdos132.NineQuartetCensus.Binding79.geometry547.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry547.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry547.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding79.geometry547.circles=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry547.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry547.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding79.row547_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row547 Erdos132.IntegralProjection.Page26.model547 Erdos132.IntegralProjection.Page26.old547 Erdos132.IntegralAnchor.Page79.row547 Erdos132.NineQuartetCensus.Binding79.geometry547
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page26.row547_consistent (by decide)
    Erdos132.NineProjective.Page39.row547_checked Erdos132.IntegralProjection.Page26.row547_checked
    align Erdos132.NineQuartetCensus.Page79.row547 Erdos132.NineQuartetCensus.Binding79.labels547 geometry counts Erdos132.NineQuartetCensus.Page79.row547_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row547_three

theorem row548_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x75b61d00374ba5d22b34404c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row548.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower79.row548_checked
  have info : Erdos132.NineQuartetCensus.Binding79.geometry548.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry548.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry548.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding79.geometry548.circles=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry548.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry548.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding79.row548_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row548 Erdos132.IntegralProjection.Page26.model548 Erdos132.IntegralProjection.Page26.old548 Erdos132.IntegralAnchor.Page79.row548 Erdos132.NineQuartetCensus.Binding79.geometry548
    ⟨1,2,1080⟩ ⟨1,2,1080⟩ _ Erdos132.IntegralReference.Page26.row548_consistent (by decide)
    Erdos132.NineProjective.Page39.row548_checked Erdos132.IntegralProjection.Page26.row548_checked
    align Erdos132.NineQuartetCensus.Page79.row548 Erdos132.NineQuartetCensus.Binding79.labels548 geometry counts Erdos132.NineQuartetCensus.Page79.row548_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row548_three

theorem row550_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x5809c10a0c0062a9b92168c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row550.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower79.row550_checked
  have info : Erdos132.NineQuartetCensus.Binding79.geometry550.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry550.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry550.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding79.geometry550.circles=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry550.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding79.geometry550.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding79.row550_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row550 Erdos132.IntegralProjection.Page26.model550 Erdos132.IntegralProjection.Page26.old550 Erdos132.IntegralAnchor.Page79.row550 Erdos132.NineQuartetCensus.Binding79.geometry550
    ⟨1,2,8976⟩ ⟨1,2,8976⟩ _ Erdos132.IntegralReference.Page26.row550_consistent (by decide)
    Erdos132.NineProjective.Page39.row550_checked Erdos132.IntegralProjection.Page26.row550_checked
    align Erdos132.NineQuartetCensus.Page79.row550 Erdos132.NineQuartetCensus.Binding79.labels550 geometry counts Erdos132.NineQuartetCensus.Page79.row550_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row550_three

end Erdos132.NineQuartetCensus.Physical79
