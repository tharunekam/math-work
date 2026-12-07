import NineCoreRealization
import NineLowerPage90
import NineQuartetPage90
import IntegralBindingPage30

namespace Erdos132.NineQuartetCensus.Physical90
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row609_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x8ad51dae93648db48a7256e4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row609.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower90.row609_checked
  have info : Erdos132.NineQuartetCensus.Binding90.geometry609.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry609.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry609.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding90.geometry609.circles=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry609.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry609.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding90.row609_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row609 Erdos132.IntegralProjection.Page30.model609 Erdos132.IntegralProjection.Page30.old609 Erdos132.IntegralAnchor.Page90.row609 Erdos132.NineQuartetCensus.Binding90.geometry609
    ⟨1,2,31967895960⟩ ⟨1,2,31967895960⟩ _ Erdos132.IntegralReference.Page30.row609_consistent (by decide)
    Erdos132.NineProjective.Page45.row609_checked Erdos132.IntegralProjection.Page30.row609_checked
    align Erdos132.NineQuartetCensus.Page90.row609 Erdos132.NineQuartetCensus.Binding90.labels609 geometry counts Erdos132.NineQuartetCensus.Page90.row609_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row609_three

theorem row611_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24a962a6da4daa4b2c711b24688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row611.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower90.row611_checked
  have info : Erdos132.NineQuartetCensus.Binding90.geometry611.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry611.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry611.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding90.geometry611.circles=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry611.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry611.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding90.row611_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row611 Erdos132.IntegralProjection.Page30.model611 Erdos132.IntegralProjection.Page30.old611 Erdos132.IntegralAnchor.Page90.row611 Erdos132.NineQuartetCensus.Binding90.geometry611
    ⟨1,3,360⟩ ⟨1,3,360⟩ _ Erdos132.IntegralReference.Page30.row611_consistent (by decide)
    Erdos132.NineProjective.Page45.row611_checked Erdos132.IntegralProjection.Page30.row611_checked
    align Erdos132.NineQuartetCensus.Page90.row611 Erdos132.NineQuartetCensus.Binding90.labels611 geometry counts Erdos132.NineQuartetCensus.Page90.row611_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row611_three

theorem row612_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6db2a914a4c46a10a34b564688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row612.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower90.row612_checked
  have info : Erdos132.NineQuartetCensus.Binding90.geometry612.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry612.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry612.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding90.geometry612.circles=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry612.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry612.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding90.row612_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row612 Erdos132.IntegralProjection.Page30.model612 Erdos132.IntegralProjection.Page30.old612 Erdos132.IntegralAnchor.Page90.row612 Erdos132.NineQuartetCensus.Binding90.geometry612
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page30.row612_consistent (by decide)
    Erdos132.NineProjective.Page45.row612_checked Erdos132.IntegralProjection.Page30.row612_checked
    align Erdos132.NineQuartetCensus.Page90.row612 Erdos132.NineQuartetCensus.Binding90.labels612 geometry counts Erdos132.NineQuartetCensus.Page90.row612_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row612_three

theorem row615_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49256a4eb42aad002b08402c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row615.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower90.row615_checked
  have info : Erdos132.NineQuartetCensus.Binding90.geometry615.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry615.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry615.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding90.geometry615.circles=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry615.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry615.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding90.row615_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row615 Erdos132.IntegralProjection.Page30.model615 Erdos132.IntegralProjection.Page30.old615 Erdos132.IntegralAnchor.Page90.row615 Erdos132.NineQuartetCensus.Binding90.geometry615
    ⟨1,2,1800⟩ ⟨1,2,1800⟩ _ Erdos132.IntegralReference.Page30.row615_consistent (by decide)
    Erdos132.NineProjective.Page45.row615_checked Erdos132.IntegralProjection.Page30.row615_checked
    align Erdos132.NineQuartetCensus.Page90.row615 Erdos132.NineQuartetCensus.Binding90.labels615 geometry counts Erdos132.NineQuartetCensus.Page90.row615_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row615_three

theorem row616_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6246c56db149ae50e1a2a22c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page45.row616.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower90.row616_checked
  have info : Erdos132.NineQuartetCensus.Binding90.geometry616.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry616.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry616.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding90.geometry616.circles=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry616.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding90.geometry616.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding90.row616_checked
  exact realized_nine_core Erdos132.NineProjective.Page45.row616 Erdos132.IntegralProjection.Page30.model616 Erdos132.IntegralProjection.Page30.old616 Erdos132.IntegralAnchor.Page90.row616 Erdos132.NineQuartetCensus.Binding90.geometry616
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page30.row616_consistent (by decide)
    Erdos132.NineProjective.Page45.row616_checked Erdos132.IntegralProjection.Page30.row616_checked
    align Erdos132.NineQuartetCensus.Page90.row616 Erdos132.NineQuartetCensus.Binding90.labels616 geometry counts Erdos132.NineQuartetCensus.Page90.row616_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row616_three

end Erdos132.NineQuartetCensus.Physical90
