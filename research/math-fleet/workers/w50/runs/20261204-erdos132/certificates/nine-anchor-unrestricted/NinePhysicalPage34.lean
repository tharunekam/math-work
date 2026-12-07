import NineCoreRealization
import NineLowerPage34
import NineQuartetPage34
import IntegralBindingPage11

namespace Erdos132.NineQuartetCensus.Physical34
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row252_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x6d86930d87240932c2505423448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row252.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower34.row252_checked
  have info : Erdos132.NineQuartetCensus.Binding34.geometry252.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry252.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry252.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding34.geometry252.circles=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry252.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry252.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding34.row252_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row252 Erdos132.IntegralProjection.Page11.model252 Erdos132.IntegralProjection.Page11.old252 Erdos132.IntegralAnchor.Page34.row252 Erdos132.NineQuartetCensus.Binding34.geometry252
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page11.row252_consistent (by decide)
    Erdos132.NineProjective.Page17.row252_checked Erdos132.IntegralProjection.Page11.row252_checked
    align Erdos132.NineQuartetCensus.Page34.row252 Erdos132.NineQuartetCensus.Binding34.labels252 geometry counts Erdos132.NineQuartetCensus.Page34.row252_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row252_three

theorem row254_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x90430c12c964800321b6b823448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row254.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower34.row254_checked
  have info : Erdos132.NineQuartetCensus.Binding34.geometry254.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry254.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry254.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding34.geometry254.circles=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry254.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry254.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding34.row254_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row254 Erdos132.IntegralProjection.Page11.model254 Erdos132.IntegralProjection.Page11.old254 Erdos132.IntegralAnchor.Page34.row254 Erdos132.NineQuartetCensus.Binding34.geometry254
    ⟨1,2,48⟩ ⟨1,2,48⟩ _ Erdos132.IntegralReference.Page11.row254_consistent (by decide)
    Erdos132.NineProjective.Page17.row254_checked Erdos132.IntegralProjection.Page11.row254_checked
    align Erdos132.NineQuartetCensus.Page34.row254 Erdos132.NineQuartetCensus.Binding34.labels254 geometry counts Erdos132.NineQuartetCensus.Page34.row254_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row254_three

theorem row255_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4934026935226047054cca23448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row255.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower34.row255_checked
  have info : Erdos132.NineQuartetCensus.Binding34.geometry255.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry255.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry255.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding34.geometry255.circles=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry255.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry255.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding34.row255_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row255 Erdos132.IntegralProjection.Page11.model255 Erdos132.IntegralProjection.Page11.old255 Erdos132.IntegralAnchor.Page34.row255 Erdos132.NineQuartetCensus.Binding34.geometry255
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page11.row255_consistent (by decide)
    Erdos132.NineProjective.Page17.row255_checked Erdos132.IntegralProjection.Page11.row255_checked
    align Erdos132.NineQuartetCensus.Page34.row255 Erdos132.NineQuartetCensus.Binding34.labels255 geometry counts Erdos132.NineQuartetCensus.Page34.row255_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row255_three

theorem row256_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x492514554aa44ad3614e1a63448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row256.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower34.row256_checked
  have info : Erdos132.NineQuartetCensus.Binding34.geometry256.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry256.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry256.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding34.geometry256.circles=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry256.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry256.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding34.row256_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row256 Erdos132.IntegralProjection.Page11.model256 Erdos132.IntegralProjection.Page11.old256 Erdos132.IntegralAnchor.Page34.row256 Erdos132.NineQuartetCensus.Binding34.geometry256
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page11.row256_consistent (by decide)
    Erdos132.NineProjective.Page17.row256_checked Erdos132.IntegralProjection.Page11.row256_checked
    align Erdos132.NineQuartetCensus.Page34.row256 Erdos132.NineQuartetCensus.Binding34.labels256 geometry counts Erdos132.NineQuartetCensus.Page34.row256_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row256_three

theorem row258_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49252255456c5542a5465363448 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page17.row258.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower34.row258_checked
  have info : Erdos132.NineQuartetCensus.Binding34.geometry258.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry258.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry258.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding34.geometry258.circles=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry258.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding34.geometry258.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding34.row258_checked
  exact realized_nine_core Erdos132.NineProjective.Page17.row258 Erdos132.IntegralProjection.Page11.model258 Erdos132.IntegralProjection.Page11.old258 Erdos132.IntegralAnchor.Page34.row258 Erdos132.NineQuartetCensus.Binding34.geometry258
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page11.row258_consistent (by decide)
    Erdos132.NineProjective.Page17.row258_checked Erdos132.IntegralProjection.Page11.row258_checked
    align Erdos132.NineQuartetCensus.Page34.row258 Erdos132.NineQuartetCensus.Binding34.labels258 geometry counts Erdos132.NineQuartetCensus.Page34.row258_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row258_three

end Erdos132.NineQuartetCensus.Physical34
