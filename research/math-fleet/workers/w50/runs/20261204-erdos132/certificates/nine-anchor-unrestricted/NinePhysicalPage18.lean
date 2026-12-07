import NineCoreRealization
import NineLowerPage18
import NineQuartetPage18
import IntegralBindingPage06

namespace Erdos132.NineQuartetCensus.Physical18
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row150_three (f : Fin 13 ↪ Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=5) 0x6db71c6636497206cc8c2303408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row150.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower18.row150_checked
  have info : Erdos132.NineQuartetCensus.Binding18.geometry150.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry150.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry150.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding18.geometry150.circles=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry150.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry150.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding18.row150_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row150 Erdos132.IntegralProjection.Page06.model150 Erdos132.IntegralProjection.Page06.old150 Erdos132.IntegralAnchor.Page18.row150 Erdos132.NineQuartetCensus.Binding18.geometry150
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page06.row150_consistent (by decide)
    Erdos132.NineProjective.Page09.row150_checked Erdos132.IntegralProjection.Page06.row150_checked
    align Erdos132.NineQuartetCensus.Page18.row150 Erdos132.NineQuartetCensus.Binding18.labels150 geometry counts Erdos132.NineQuartetCensus.Page18.row150_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row150_three

theorem row151_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb5954d50b6485030884c340b408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row151.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower18.row151_checked
  have info : Erdos132.NineQuartetCensus.Binding18.geometry151.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry151.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry151.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding18.geometry151.circles=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry151.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry151.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding18.row151_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row151 Erdos132.IntegralProjection.Page06.model151 Erdos132.IntegralProjection.Page06.old151 Erdos132.IntegralAnchor.Page18.row151 Erdos132.NineQuartetCensus.Binding18.geometry151
    ⟨1,2,1260⟩ ⟨1,2,2520⟩ _ Erdos132.IntegralReference.Page06.row151_consistent (by decide)
    Erdos132.NineProjective.Page09.row151_checked Erdos132.IntegralProjection.Page06.row151_checked
    align Erdos132.NineQuartetCensus.Page18.row151 Erdos132.NineQuartetCensus.Binding18.labels151 geometry counts Erdos132.NineQuartetCensus.Page18.row151_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row151_three

theorem row152_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x49251390d60b32c4e226384b408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row152.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower18.row152_checked
  have info : Erdos132.NineQuartetCensus.Binding18.geometry152.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry152.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry152.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding18.geometry152.circles=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry152.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry152.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding18.row152_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row152 Erdos132.IntegralProjection.Page06.model152 Erdos132.IntegralProjection.Page06.old152 Erdos132.IntegralAnchor.Page18.row152 Erdos132.NineQuartetCensus.Binding18.geometry152
    ⟨1,2,7560⟩ ⟨1,2,7560⟩ _ Erdos132.IntegralReference.Page06.row152_consistent (by decide)
    Erdos132.NineProjective.Page09.row152_checked Erdos132.IntegralProjection.Page06.row152_checked
    align Erdos132.NineQuartetCensus.Page18.row152 Erdos132.NineQuartetCensus.Binding18.labels152 geometry counts Erdos132.NineQuartetCensus.Page18.row152_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row152_three

theorem row153_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x4808926594ab4408435020cb408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row153.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower18.row153_checked
  have info : Erdos132.NineQuartetCensus.Binding18.geometry153.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry153.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry153.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding18.geometry153.circles=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry153.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry153.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding18.row153_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row153 Erdos132.IntegralProjection.Page06.model153 Erdos132.IntegralProjection.Page06.old153 Erdos132.IntegralAnchor.Page18.row153 Erdos132.NineQuartetCensus.Binding18.geometry153
    ⟨1,2,180⟩ ⟨1,2,180⟩ _ Erdos132.IntegralReference.Page06.row153_consistent (by decide)
    Erdos132.NineProjective.Page09.row153_checked Erdos132.IntegralProjection.Page06.row153_checked
    align Erdos132.NineQuartetCensus.Page18.row153 Erdos132.NineQuartetCensus.Binding18.labels153 geometry counts Erdos132.NineQuartetCensus.Page18.row153_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row153_three

theorem row154_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x921a6930924b4030130800d3408 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page09.row154.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower18.row154_checked
  have info : Erdos132.NineQuartetCensus.Binding18.geometry154.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry154.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry154.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding18.geometry154.circles=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry154.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding18.geometry154.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding18.row154_checked
  exact realized_nine_core Erdos132.NineProjective.Page09.row154 Erdos132.IntegralProjection.Page06.model154 Erdos132.IntegralProjection.Page06.old154 Erdos132.IntegralAnchor.Page18.row154 Erdos132.NineQuartetCensus.Binding18.geometry154
    ⟨1,2,90⟩ ⟨1,2,90⟩ _ Erdos132.IntegralReference.Page06.row154_consistent (by decide)
    Erdos132.NineProjective.Page09.row154_checked Erdos132.IntegralProjection.Page06.row154_checked
    align Erdos132.NineQuartetCensus.Page18.row154 Erdos132.NineQuartetCensus.Binding18.labels154 geometry counts Erdos132.NineQuartetCensus.Page18.row154_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row154_three

end Erdos132.NineQuartetCensus.Physical18
