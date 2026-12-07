import NineCoreRealization
import NineLowerPage83
import NineQuartetPage83
import IntegralBindingPage27

namespace Erdos132.NineQuartetCensus.Physical83
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row569_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x8e466424b8d32e28644ca854688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row569.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower83.row569_checked
  have info : Erdos132.NineQuartetCensus.Binding83.geometry569.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry569.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry569.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding83.geometry569.circles=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry569.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry569.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding83.row569_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row569 Erdos132.IntegralProjection.Page27.model569 Erdos132.IntegralProjection.Page27.old569 Erdos132.IntegralAnchor.Page83.row569 Erdos132.NineQuartetCensus.Binding83.geometry569
    ⟨1,2,1080⟩ ⟨1,2,1080⟩ _ Erdos132.IntegralReference.Page27.row569_consistent (by decide)
    Erdos132.NineProjective.Page41.row569_checked Erdos132.IntegralProjection.Page27.row569_checked
    align Erdos132.NineQuartetCensus.Page83.row569 Erdos132.NineQuartetCensus.Binding83.labels569 geometry counts Erdos132.NineQuartetCensus.Page83.row569_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row569_three

theorem row571_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9241240a042089c4148dd0d4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row571.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower83.row571_checked
  have info : Erdos132.NineQuartetCensus.Binding83.geometry571.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry571.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry571.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding83.geometry571.circles=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry571.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry571.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding83.row571_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row571 Erdos132.IntegralProjection.Page27.model571 Erdos132.IntegralProjection.Page27.old571 Erdos132.IntegralAnchor.Page83.row571 Erdos132.NineQuartetCensus.Binding83.geometry571
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page27.row571_consistent (by decide)
    Erdos132.NineProjective.Page41.row571_checked Erdos132.IntegralProjection.Page27.row571_checked
    align Erdos132.NineQuartetCensus.Page83.row571 Erdos132.NineQuartetCensus.Binding83.labels571 geometry counts Erdos132.NineQuartetCensus.Page83.row571_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row571_three

theorem row573_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9044e48e4a44b1010b88b8d4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row573.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower83.row573_checked
  have info : Erdos132.NineQuartetCensus.Binding83.geometry573.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry573.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry573.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding83.geometry573.circles=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry573.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry573.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding83.row573_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row573 Erdos132.IntegralProjection.Page27.model573 Erdos132.IntegralProjection.Page27.old573 Erdos132.IntegralAnchor.Page83.row573 Erdos132.NineQuartetCensus.Binding83.geometry573
    ⟨1,2,18⟩ ⟨1,2,18⟩ _ Erdos132.IntegralReference.Page27.row573_consistent (by decide)
    Erdos132.NineProjective.Page41.row573_checked Erdos132.IntegralProjection.Page27.row573_checked
    align Erdos132.NineQuartetCensus.Page83.row573 Erdos132.NineQuartetCensus.Binding83.labels573 geometry counts Erdos132.NineQuartetCensus.Page83.row573_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row573_three

theorem row574_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x92451496551d89c122b52ad4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row574.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower83.row574_checked
  have info : Erdos132.NineQuartetCensus.Binding83.geometry574.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry574.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry574.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding83.geometry574.circles=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry574.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry574.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding83.row574_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row574 Erdos132.IntegralProjection.Page27.model574 Erdos132.IntegralProjection.Page27.old574 Erdos132.IntegralAnchor.Page83.row574 Erdos132.NineQuartetCensus.Binding83.geometry574
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page27.row574_consistent (by decide)
    Erdos132.NineProjective.Page41.row574_checked Erdos132.IntegralProjection.Page27.row574_checked
    align Erdos132.NineQuartetCensus.Page83.row574 Erdos132.NineQuartetCensus.Binding83.labels574 geometry counts Erdos132.NineQuartetCensus.Page83.row574_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row574_three

theorem row575_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24928aa4d48aa5bb4a4e3ad4688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page41.row575.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower83.row575_checked
  have info : Erdos132.NineQuartetCensus.Binding83.geometry575.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry575.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry575.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding83.geometry575.circles=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry575.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding83.geometry575.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding83.row575_checked
  exact realized_nine_core Erdos132.NineProjective.Page41.row575 Erdos132.IntegralProjection.Page27.model575 Erdos132.IntegralProjection.Page27.old575 Erdos132.IntegralAnchor.Page83.row575 Erdos132.NineQuartetCensus.Binding83.geometry575
    ⟨1,2,360⟩ ⟨1,2,360⟩ _ Erdos132.IntegralReference.Page27.row575_consistent (by decide)
    Erdos132.NineProjective.Page41.row575_checked Erdos132.IntegralProjection.Page27.row575_checked
    align Erdos132.NineQuartetCensus.Page83.row575 Erdos132.NineQuartetCensus.Binding83.labels575 geometry counts Erdos132.NineQuartetCensus.Page83.row575_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row575_three

end Erdos132.NineQuartetCensus.Physical83
