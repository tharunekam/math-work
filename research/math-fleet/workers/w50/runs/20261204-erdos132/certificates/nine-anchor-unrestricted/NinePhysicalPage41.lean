import NineCoreRealization
import NineLowerPage41
import NineQuartetPage41
import IntegralBindingPage13

namespace Erdos132.NineQuartetCensus.Physical41
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row297_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6dd61badd70316575ba04963088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row297.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower41.row297_checked
  have info : Erdos132.NineQuartetCensus.Binding41.geometry297.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry297.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry297.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding41.geometry297.circles=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry297.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry297.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding41.row297_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row297 Erdos132.IntegralProjection.Page13.model297 Erdos132.IntegralProjection.Page13.old297 Erdos132.IntegralAnchor.Page41.row297 Erdos132.NineQuartetCensus.Binding41.geometry297
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page13.row297_consistent (by decide)
    Erdos132.NineProjective.Page20.row297_checked Erdos132.IntegralProjection.Page13.row297_checked
    align Erdos132.NineQuartetCensus.Page41.row297 Erdos132.NineQuartetCensus.Binding41.labels297 geometry counts Erdos132.NineQuartetCensus.Page41.row297_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row297_three

theorem row298_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x24984b8498e3865acca23b63088 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row298.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower41.row298_checked
  have info : Erdos132.NineQuartetCensus.Binding41.geometry298.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry298.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry298.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding41.geometry298.circles=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry298.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry298.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding41.row298_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row298 Erdos132.IntegralProjection.Page13.model298 Erdos132.IntegralProjection.Page13.old298 Erdos132.IntegralAnchor.Page41.row298 Erdos132.NineQuartetCensus.Binding41.geometry298
    ⟨1,3,180⟩ ⟨1,3,180⟩ _ Erdos132.IntegralReference.Page13.row298_consistent (by decide)
    Erdos132.NineProjective.Page20.row298_checked Erdos132.IntegralProjection.Page13.row298_checked
    align Erdos132.NineQuartetCensus.Page41.row298 Erdos132.NineQuartetCensus.Binding41.labels298 geometry counts Erdos132.NineQuartetCensus.Page41.row298_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row298_three

theorem row299_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x95480889384404806304a440288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row299.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower41.row299_checked
  have info : Erdos132.NineQuartetCensus.Binding41.geometry299.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry299.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry299.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding41.geometry299.circles=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry299.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry299.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding41.row299_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row299 Erdos132.IntegralProjection.Page13.model299 Erdos132.IntegralProjection.Page13.old299 Erdos132.IntegralAnchor.Page41.row299 Erdos132.NineQuartetCensus.Binding41.geometry299
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page13.row299_consistent (by decide)
    Erdos132.NineProjective.Page20.row299_checked Erdos132.IntegralProjection.Page13.row299_checked
    align Erdos132.NineQuartetCensus.Page41.row299 Erdos132.NineQuartetCensus.Binding41.labels299 geometry counts Erdos132.NineQuartetCensus.Page41.row299_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row299_three

theorem row300_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xac2543b50b65a5916a49c658288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row300.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower41.row300_checked
  have info : Erdos132.NineQuartetCensus.Binding41.geometry300.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry300.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry300.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding41.geometry300.circles=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry300.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry300.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding41.row300_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row300 Erdos132.IntegralProjection.Page13.model300 Erdos132.IntegralProjection.Page13.old300 Erdos132.IntegralAnchor.Page41.row300 Erdos132.NineQuartetCensus.Binding41.geometry300
    ⟨1,2,34020⟩ ⟨1,2,34020⟩ _ Erdos132.IntegralReference.Page13.row300_consistent (by decide)
    Erdos132.NineProjective.Page20.row300_checked Erdos132.IntegralProjection.Page13.row300_checked
    align Erdos132.NineQuartetCensus.Page41.row300 Erdos132.NineQuartetCensus.Binding41.labels300 geometry counts Erdos132.NineQuartetCensus.Page41.row300_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row300_three

theorem row301_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d16d0eb143a108c5093518288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page20.row301.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower41.row301_checked
  have info : Erdos132.NineQuartetCensus.Binding41.geometry301.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry301.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry301.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding41.geometry301.circles=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry301.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding41.geometry301.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding41.row301_checked
  exact realized_nine_core Erdos132.NineProjective.Page20.row301 Erdos132.IntegralProjection.Page13.model301 Erdos132.IntegralProjection.Page13.old301 Erdos132.IntegralAnchor.Page41.row301 Erdos132.NineQuartetCensus.Binding41.geometry301
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page13.row301_consistent (by decide)
    Erdos132.NineProjective.Page20.row301_checked Erdos132.IntegralProjection.Page13.row301_checked
    align Erdos132.NineQuartetCensus.Page41.row301 Erdos132.NineQuartetCensus.Binding41.labels301 geometry counts Erdos132.NineQuartetCensus.Page41.row301_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row301_three

end Erdos132.NineQuartetCensus.Physical41
