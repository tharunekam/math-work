import NineCoreRealization
import NineLowerPage30
import NineQuartetPage30
import IntegralBindingPage10

namespace Erdos132.NineQuartetCensus.Physical30
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row228_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4927129206844832c84158c3448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row228.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower30.row228_checked
  have info : Erdos132.NineQuartetCensus.Binding30.geometry228.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry228.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry228.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding30.geometry228.circles=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry228.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry228.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding30.row228_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row228 Erdos132.IntegralProjection.Page10.model228 Erdos132.IntegralProjection.Page10.old228 Erdos132.IntegralAnchor.Page30.row228 Erdos132.NineQuartetCensus.Binding30.geometry228
    ⟨1,2,2430⟩ ⟨1,2,2430⟩ _ Erdos132.IntegralReference.Page10.row228_consistent (by decide)
    Erdos132.NineProjective.Page15.row228_checked Erdos132.IntegralProjection.Page10.row228_checked
    align Erdos132.NineQuartetCensus.Page30.row228 Erdos132.NineQuartetCensus.Binding30.labels228 geometry counts Erdos132.NineQuartetCensus.Page30.row228_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row228_three

theorem row229_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6c0adba5d74074534064b303448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row229.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower30.row229_checked
  have info : Erdos132.NineQuartetCensus.Binding30.geometry229.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry229.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry229.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding30.geometry229.circles=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry229.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry229.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding30.row229_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row229 Erdos132.IntegralProjection.Page10.model229 Erdos132.IntegralProjection.Page10.old229 Erdos132.IntegralAnchor.Page30.row229 Erdos132.NineQuartetCensus.Binding30.geometry229
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page10.row229_consistent (by decide)
    Erdos132.NineProjective.Page15.row229_checked Erdos132.IntegralProjection.Page10.row229_checked
    align Erdos132.NineQuartetCensus.Page30.row229 Erdos132.NineQuartetCensus.Binding30.labels229 geometry counts Erdos132.NineQuartetCensus.Page30.row229_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row229_three

theorem row230_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6c0add75ba85694140695503448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row230.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower30.row230_checked
  have info : Erdos132.NineQuartetCensus.Binding30.geometry230.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry230.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry230.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding30.geometry230.circles=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry230.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry230.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding30.row230_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row230 Erdos132.IntegralProjection.Page10.model230 Erdos132.IntegralProjection.Page10.old230 Erdos132.IntegralAnchor.Page30.row230 Erdos132.NineQuartetCensus.Binding30.geometry230
    ⟨1,2,1260⟩ ⟨1,2,1260⟩ _ Erdos132.IntegralReference.Page10.row230_consistent (by decide)
    Erdos132.NineProjective.Page15.row230_checked Erdos132.IntegralProjection.Page10.row230_checked
    align Erdos132.NineQuartetCensus.Page30.row230 Erdos132.NineQuartetCensus.Binding30.labels230 geometry counts Erdos132.NineQuartetCensus.Page30.row230_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row230_three

theorem row231_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d16d12882872b928619703448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row231.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower30.row231_checked
  have info : Erdos132.NineQuartetCensus.Binding30.geometry231.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry231.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry231.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding30.geometry231.circles=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry231.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry231.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding30.row231_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row231 Erdos132.IntegralProjection.Page10.model231 Erdos132.IntegralProjection.Page10.old231 Erdos132.IntegralAnchor.Page30.row231 Erdos132.NineQuartetCensus.Binding30.geometry231
    ⟨1,2,8820⟩ ⟨1,2,8820⟩ _ Erdos132.IntegralReference.Page10.row231_consistent (by decide)
    Erdos132.NineProjective.Page15.row231_checked Erdos132.IntegralProjection.Page10.row231_checked
    align Erdos132.NineQuartetCensus.Page30.row231 Erdos132.NineQuartetCensus.Binding30.labels231 geometry counts Erdos132.NineQuartetCensus.Page30.row231_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row231_three

theorem row232_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x513492714618890298315703448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page15.row232.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower30.row232_checked
  have info : Erdos132.NineQuartetCensus.Binding30.geometry232.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry232.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry232.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding30.geometry232.circles=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry232.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding30.geometry232.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding30.row232_checked
  exact realized_nine_core Erdos132.NineProjective.Page15.row232 Erdos132.IntegralProjection.Page10.model232 Erdos132.IntegralProjection.Page10.old232 Erdos132.IntegralAnchor.Page30.row232 Erdos132.NineQuartetCensus.Binding30.geometry232
    ⟨1,2,4860⟩ ⟨1,2,4860⟩ _ Erdos132.IntegralReference.Page10.row232_consistent (by decide)
    Erdos132.NineProjective.Page15.row232_checked Erdos132.IntegralProjection.Page10.row232_checked
    align Erdos132.NineQuartetCensus.Page30.row232 Erdos132.NineQuartetCensus.Binding30.labels232 geometry counts Erdos132.NineQuartetCensus.Page30.row232_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row232_three

end Erdos132.NineQuartetCensus.Physical30
