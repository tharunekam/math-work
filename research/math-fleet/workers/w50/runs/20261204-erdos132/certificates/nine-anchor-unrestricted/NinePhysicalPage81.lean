import NineCoreRealization
import NineLowerPage81
import NineQuartetPage81
import IntegralBindingPage27

namespace Erdos132.NineQuartetCensus.Physical81
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row558_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0xd911805864486342470c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row558.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower81.row558_checked
  have info : Erdos132.NineQuartetCensus.Binding81.geometry558.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry558.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry558.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding81.geometry558.circles=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry558.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry558.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding81.row558_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row558 Erdos132.IntegralProjection.Page27.model558 Erdos132.IntegralProjection.Page27.old558 Erdos132.IntegralAnchor.Page81.row558 Erdos132.NineQuartetCensus.Binding81.geometry558
    ⟨1,2,2520⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page27.row558_consistent (by decide)
    Erdos132.NineProjective.Page40.row558_checked Erdos132.IntegralProjection.Page27.row558_checked
    align Erdos132.NineQuartetCensus.Page81.row558 Erdos132.NineQuartetCensus.Binding81.labels558 geometry counts Erdos132.NineQuartetCensus.Page81.row558_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row558_three

theorem row559_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x514b65a2d88db0a16170ab0c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row559.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower81.row559_checked
  have info : Erdos132.NineQuartetCensus.Binding81.geometry559.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry559.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry559.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding81.geometry559.circles=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry559.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry559.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding81.row559_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row559 Erdos132.IntegralProjection.Page27.model559 Erdos132.IntegralProjection.Page27.old559 Erdos132.IntegralAnchor.Page81.row559 Erdos132.NineQuartetCensus.Binding81.geometry559
    ⟨1,2,210⟩ ⟨1,2,210⟩ _ Erdos132.IntegralReference.Page27.row559_consistent (by decide)
    Erdos132.NineProjective.Page40.row559_checked Erdos132.IntegralProjection.Page27.row559_checked
    align Erdos132.NineQuartetCensus.Page81.row559 Erdos132.NineQuartetCensus.Binding81.labels559 geometry counts Erdos132.NineQuartetCensus.Page81.row559_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row559_three

theorem row560_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92152435192c451aa1a5354c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row560.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower81.row560_checked
  have info : Erdos132.NineQuartetCensus.Binding81.geometry560.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry560.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry560.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding81.geometry560.circles=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry560.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry560.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding81.row560_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row560 Erdos132.IntegralProjection.Page27.model560 Erdos132.IntegralProjection.Page27.old560 Erdos132.IntegralAnchor.Page81.row560 Erdos132.NineQuartetCensus.Binding81.geometry560
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page27.row560_consistent (by decide)
    Erdos132.NineProjective.Page40.row560_checked Erdos132.IntegralProjection.Page27.row560_checked
    align Erdos132.NineQuartetCensus.Page81.row560 Erdos132.NineQuartetCensus.Binding81.labels560 geometry counts Erdos132.NineQuartetCensus.Page81.row560_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row560_three

theorem row561_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xc011304c14085c6e326454c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row561.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower81.row561_checked
  have info : Erdos132.NineQuartetCensus.Binding81.geometry561.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry561.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry561.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding81.geometry561.circles=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry561.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry561.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding81.row561_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row561 Erdos132.IntegralProjection.Page27.model561 Erdos132.IntegralProjection.Page27.old561 Erdos132.IntegralAnchor.Page81.row561 Erdos132.NineQuartetCensus.Binding81.geometry561
    ⟨1,2,2520⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page27.row561_consistent (by decide)
    Erdos132.NineProjective.Page40.row561_checked Erdos132.IntegralProjection.Page27.row561_checked
    align Erdos132.NineQuartetCensus.Page81.row561 Erdos132.NineQuartetCensus.Binding81.labels561 geometry counts Erdos132.NineQuartetCensus.Page81.row561_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row561_three

theorem row563_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x821124361b4404194c89db4c688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page40.row563.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower81.row563_checked
  have info : Erdos132.NineQuartetCensus.Binding81.geometry563.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry563.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry563.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding81.geometry563.circles=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry563.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding81.geometry563.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding81.row563_checked
  exact realized_nine_core Erdos132.NineProjective.Page40.row563 Erdos132.IntegralProjection.Page27.model563 Erdos132.IntegralProjection.Page27.old563 Erdos132.IntegralAnchor.Page81.row563 Erdos132.NineQuartetCensus.Binding81.geometry563
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page27.row563_consistent (by decide)
    Erdos132.NineProjective.Page40.row563_checked Erdos132.IntegralProjection.Page27.row563_checked
    align Erdos132.NineQuartetCensus.Page81.row563 Erdos132.NineQuartetCensus.Binding81.labels563 geometry counts Erdos132.NineQuartetCensus.Page81.row563_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row563_three

end Erdos132.NineQuartetCensus.Physical81
