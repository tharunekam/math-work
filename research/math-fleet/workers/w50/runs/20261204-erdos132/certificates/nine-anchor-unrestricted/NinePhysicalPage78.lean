import NineCoreRealization
import NineLowerPage78
import NineQuartetPage78
import IntegralBindingPage26

namespace Erdos132.NineQuartetCensus.Physical78
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row539_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9238a4482704503a1a560084688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row539.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower78.row539_checked
  have info : Erdos132.NineQuartetCensus.Binding78.geometry539.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry539.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry539.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding78.geometry539.circles=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry539.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry539.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding78.row539_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row539 Erdos132.IntegralProjection.Page26.model539 Erdos132.IntegralProjection.Page26.old539 Erdos132.IntegralAnchor.Page78.row539 Erdos132.NineQuartetCensus.Binding78.geometry539
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page26.row539_consistent (by decide)
    Erdos132.NineProjective.Page39.row539_checked Erdos132.IntegralProjection.Page26.row539_checked
    align Erdos132.NineQuartetCensus.Page78.row539 Erdos132.NineQuartetCensus.Binding78.labels539 geometry counts Erdos132.NineQuartetCensus.Page78.row539_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row539_three

theorem row540_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x9248618088e190030885b304688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row540.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower78.row540_checked
  have info : Erdos132.NineQuartetCensus.Binding78.geometry540.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry540.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry540.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding78.geometry540.circles=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry540.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry540.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding78.row540_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row540 Erdos132.IntegralProjection.Page26.model540 Erdos132.IntegralProjection.Page26.old540 Erdos132.IntegralAnchor.Page78.row540 Erdos132.NineQuartetCensus.Binding78.geometry540
    ⟨1,2,360⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page26.row540_consistent (by decide)
    Erdos132.NineProjective.Page39.row540_checked Erdos132.IntegralProjection.Page26.row540_checked
    align Erdos132.NineQuartetCensus.Page78.row540 Erdos132.NineQuartetCensus.Binding78.labels540 geometry counts Erdos132.NineQuartetCensus.Page78.row540_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row540_three

theorem row541_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6c04d16d10515c308a1c904688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row541.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower78.row541_checked
  have info : Erdos132.NineQuartetCensus.Binding78.geometry541.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry541.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry541.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding78.geometry541.circles=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry541.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry541.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding78.row541_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row541 Erdos132.IntegralProjection.Page26.model541 Erdos132.IntegralProjection.Page26.old541 Erdos132.IntegralAnchor.Page78.row541 Erdos132.NineQuartetCensus.Binding78.geometry541
    ⟨1,2,720⟩ ⟨1,2,720⟩ _ Erdos132.IntegralReference.Page26.row541_consistent (by decide)
    Erdos132.NineProjective.Page39.row541_checked Erdos132.IntegralProjection.Page26.row541_checked
    align Erdos132.NineQuartetCensus.Page78.row541 Erdos132.NineQuartetCensus.Binding78.labels541 geometry counts Erdos132.NineQuartetCensus.Page78.row541_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row541_three

theorem row542_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x249208348a450589480dd744688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row542.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower78.row542_checked
  have info : Erdos132.NineQuartetCensus.Binding78.geometry542.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry542.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry542.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding78.geometry542.circles=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry542.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry542.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding78.row542_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row542 Erdos132.IntegralProjection.Page26.model542 Erdos132.IntegralProjection.Page26.old542 Erdos132.IntegralAnchor.Page78.row542 Erdos132.NineQuartetCensus.Binding78.geometry542
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page26.row542_consistent (by decide)
    Erdos132.NineProjective.Page39.row542_checked Erdos132.IntegralProjection.Page26.row542_checked
    align Erdos132.NineQuartetCensus.Page78.row542 Erdos132.NineQuartetCensus.Binding78.labels542 geometry counts Erdos132.NineQuartetCensus.Page78.row542_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row542_three

theorem row543_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6db76b61d60316c758764944688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page39.row543.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower78.row543_checked
  have info : Erdos132.NineQuartetCensus.Binding78.geometry543.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry543.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry543.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding78.geometry543.circles=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry543.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding78.geometry543.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding78.row543_checked
  exact realized_nine_core Erdos132.NineProjective.Page39.row543 Erdos132.IntegralProjection.Page26.model543 Erdos132.IntegralProjection.Page26.old543 Erdos132.IntegralAnchor.Page78.row543 Erdos132.NineQuartetCensus.Binding78.geometry543
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page26.row543_consistent (by decide)
    Erdos132.NineProjective.Page39.row543_checked Erdos132.IntegralProjection.Page26.row543_checked
    align Erdos132.NineQuartetCensus.Page78.row543 Erdos132.NineQuartetCensus.Binding78.labels543 geometry counts Erdos132.NineQuartetCensus.Page78.row543_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row543_three

end Erdos132.NineQuartetCensus.Physical78
