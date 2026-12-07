import NineCoreRealization
import NineLowerPage46
import NineQuartetPage46
import IntegralBindingPage15

namespace Erdos132.NineQuartetCensus.Physical46
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row328_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d971991c29a29d063aa0853288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row328.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower46.row328_checked
  have info : Erdos132.NineQuartetCensus.Binding46.geometry328.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry328.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry328.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding46.geometry328.circles=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry328.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry328.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding46.row328_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row328 Erdos132.IntegralProjection.Page15.model328 Erdos132.IntegralProjection.Page15.old328 Erdos132.IntegralAnchor.Page46.row328 Erdos132.NineQuartetCensus.Binding46.geometry328
    ⟨1,2,8820⟩ ⟨1,2,8820⟩ _ Erdos132.IntegralReference.Page15.row328_consistent (by decide)
    Erdos132.NineProjective.Page23.row328_checked Erdos132.IntegralProjection.Page15.row328_checked
    align Erdos132.NineQuartetCensus.Page46.row328 Erdos132.NineQuartetCensus.Binding46.labels328 geometry counts Erdos132.NineQuartetCensus.Page46.row328_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row328_three

theorem row329_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x828044820212a0262853288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row329.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower46.row329_checked
  have info : Erdos132.NineQuartetCensus.Binding46.geometry329.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry329.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry329.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding46.geometry329.circles=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry329.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry329.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding46.row329_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row329 Erdos132.IntegralProjection.Page15.model329 Erdos132.IntegralProjection.Page15.old329 Erdos132.IntegralAnchor.Page46.row329 Erdos132.NineQuartetCensus.Binding46.geometry329
    ⟨1,2,1260⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page15.row329_consistent (by decide)
    Erdos132.NineProjective.Page23.row329_checked Erdos132.IntegralProjection.Page15.row329_checked
    align Erdos132.NineQuartetCensus.Page46.row329 Erdos132.NineQuartetCensus.Binding46.labels329 geometry counts Erdos132.NineQuartetCensus.Page46.row329_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row329_three

theorem row331_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb4576d6a8a45a017542cab13288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row331.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower46.row331_checked
  have info : Erdos132.NineQuartetCensus.Binding46.geometry331.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry331.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry331.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding46.geometry331.circles=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry331.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry331.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding46.row331_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row331 Erdos132.IntegralProjection.Page15.model331 Erdos132.IntegralProjection.Page15.old331 Erdos132.IntegralAnchor.Page46.row331 Erdos132.NineQuartetCensus.Binding46.geometry331
    ⟨1,2,6⟩ ⟨1,2,6⟩ _ Erdos132.IntegralReference.Page15.row331_consistent (by decide)
    Erdos132.NineProjective.Page23.row331_checked Erdos132.IntegralProjection.Page15.row331_checked
    align Erdos132.NineQuartetCensus.Page46.row331 Erdos132.NineQuartetCensus.Binding46.labels331 geometry counts Erdos132.NineQuartetCensus.Page46.row331_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row331_three

theorem row332_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x9248e31206e310901c28c11b288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row332.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower46.row332_checked
  have info : Erdos132.NineQuartetCensus.Binding46.geometry332.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry332.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry332.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding46.geometry332.circles=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry332.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry332.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding46.row332_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row332 Erdos132.IntegralProjection.Page15.model332 Erdos132.IntegralProjection.Page15.old332 Erdos132.IntegralAnchor.Page46.row332 Erdos132.NineQuartetCensus.Binding46.geometry332
    ⟨1,2,2520⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page15.row332_consistent (by decide)
    Erdos132.NineProjective.Page23.row332_checked Erdos132.IntegralProjection.Page15.row332_checked
    align Erdos132.NineQuartetCensus.Page46.row332 Erdos132.NineQuartetCensus.Binding46.labels332 geometry counts Erdos132.NineQuartetCensus.Page46.row332_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row332_three

theorem row333_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x40ac1a2811d219add96071b288 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page23.row333.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower46.row333_checked
  have info : Erdos132.NineQuartetCensus.Binding46.geometry333.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry333.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry333.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding46.geometry333.circles=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry333.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding46.geometry333.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding46.row333_checked
  exact realized_nine_core Erdos132.NineProjective.Page23.row333 Erdos132.IntegralProjection.Page15.model333 Erdos132.IntegralProjection.Page15.old333 Erdos132.IntegralAnchor.Page46.row333 Erdos132.NineQuartetCensus.Binding46.geometry333
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page15.row333_consistent (by decide)
    Erdos132.NineProjective.Page23.row333_checked Erdos132.IntegralProjection.Page15.row333_checked
    align Erdos132.NineQuartetCensus.Page46.row333 Erdos132.NineQuartetCensus.Binding46.labels333 geometry counts Erdos132.NineQuartetCensus.Page46.row333_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row333_three

end Erdos132.NineQuartetCensus.Physical46
