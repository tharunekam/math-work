import NineCoreRealization
import NineLowerPage68
import NineQuartetPage68
import IntegralBindingPage22

namespace Erdos132.NineQuartetCensus.Physical68
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Finset
open scoped Classical
set_option maxRecDepth 100000

theorem row475_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb6d42d56aa82b5801ca9911a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row475.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower68.row475_checked
  have info : Erdos132.NineQuartetCensus.Binding68.geometry475.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry475.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry475.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding68.geometry475.circles=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry475.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry475.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding68.row475_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row475 Erdos132.IntegralProjection.Page22.model475 Erdos132.IntegralProjection.Page22.old475 Erdos132.IntegralAnchor.Page68.row475 Erdos132.NineQuartetCensus.Binding68.geometry475
    ⟨1,2,1440⟩ ⟨1,2,1440⟩ _ Erdos132.IntegralReference.Page22.row475_consistent (by decide)
    Erdos132.NineProjective.Page34.row475_checked Erdos132.IntegralProjection.Page22.row475_checked
    align Erdos132.NineQuartetCensus.Page68.row475 Erdos132.NineQuartetCensus.Binding68.labels475 geometry counts Erdos132.NineQuartetCensus.Page68.row475_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row475_three

theorem row476_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9247246599116ac0d189831a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row476.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower68.row476_checked
  have info : Erdos132.NineQuartetCensus.Binding68.geometry476.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry476.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry476.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding68.geometry476.circles=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry476.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry476.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding68.row476_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row476 Erdos132.IntegralProjection.Page22.model476 Erdos132.IntegralProjection.Page22.old476 Erdos132.IntegralAnchor.Page68.row476 Erdos132.NineQuartetCensus.Binding68.geometry476
    ⟨1,2,10080⟩ ⟨1,2,10080⟩ _ Erdos132.IntegralReference.Page22.row476_consistent (by decide)
    Erdos132.NineProjective.Page34.row476_checked Erdos132.IntegralProjection.Page22.row476_checked
    align Erdos132.NineQuartetCensus.Page68.row476 Erdos132.NineQuartetCensus.Binding68.labels476 geometry counts Erdos132.NineQuartetCensus.Page68.row476_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row476_three

theorem row477_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x9247246632e171aa5395131a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row477.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower68.row477_checked
  have info : Erdos132.NineQuartetCensus.Binding68.geometry477.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry477.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry477.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding68.geometry477.circles=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry477.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry477.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding68.row477_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row477 Erdos132.IntegralProjection.Page22.model477 Erdos132.IntegralProjection.Page22.old477 Erdos132.IntegralAnchor.Page68.row477 Erdos132.NineQuartetCensus.Binding68.geometry477
    ⟨1,2,120⟩ ⟨1,2,120⟩ _ Erdos132.IntegralReference.Page22.row477_consistent (by decide)
    Erdos132.NineProjective.Page34.row477_checked Erdos132.IntegralProjection.Page22.row477_checked
    align Erdos132.NineQuartetCensus.Page68.row477 Erdos132.NineQuartetCensus.Binding68.labels477 geometry counts Erdos132.NineQuartetCensus.Page68.row477_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row477_three

theorem row478_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0xb5da6b759a91562ae929a31a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row478.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower68.row478_checked
  have info : Erdos132.NineQuartetCensus.Binding68.geometry478.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry478.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry478.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding68.geometry478.circles=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry478.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry478.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding68.row478_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row478 Erdos132.IntegralProjection.Page22.model478 Erdos132.IntegralProjection.Page22.old478 Erdos132.IntegralAnchor.Page68.row478 Erdos132.NineQuartetCensus.Binding68.geometry478
    ⟨1,2,540⟩ ⟨1,2,540⟩ _ Erdos132.IntegralReference.Page22.row478_consistent (by decide)
    Erdos132.NineProjective.Page34.row478_checked Erdos132.IntegralProjection.Page22.row478_checked
    align Erdos132.NineQuartetCensus.Page68.row478 Erdos132.NineQuartetCensus.Binding68.labels478 geometry counts Erdos132.NineQuartetCensus.Page68.row478_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row478_three

theorem row479_three (f : Fin 13 ↪ Plane) (x : Fin 6 → ℝ) (inj : Function.Injective x)
    (positive : ∀ i,0<x i) (pattern : ∀ i j : Fin 9,i<j →
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=6) 0x88000170348302985c45991a688 i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(OMA.S_erdos_132.rareDistances (univ.map f)).card := by
  letI : NeZero Erdos132.NineProjective.Page34.row479.palette := ⟨by decide⟩
  obtain ⟨frame,align⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Lower68.row479_checked
  have info : Erdos132.NineQuartetCensus.Binding68.geometry479.oldEdges=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry479.oldOccupied=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry479.histograms=true ∧
      Erdos132.NineQuartetCensus.Binding68.geometry479.circles=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry479.freeAnchors=true ∧ Erdos132.NineQuartetCensus.Binding68.geometry479.enumeration=true := by
    simpa [Erdos132.IntegralAnchor.Datum.lowerChecked,and_assoc] using frame
  obtain ⟨edges,occupied,hist,circles,free,en⟩ := info
  obtain ⟨geometry,counts⟩ := Bool.and_eq_true_iff.mp Erdos132.NineQuartetCensus.Binding68.row479_checked
  exact realized_nine_core Erdos132.NineProjective.Page34.row479 Erdos132.IntegralProjection.Page22.model479 Erdos132.IntegralProjection.Page22.old479 Erdos132.IntegralAnchor.Page68.row479 Erdos132.NineQuartetCensus.Binding68.geometry479
    ⟨1,2,69360⟩ ⟨1,2,69360⟩ _ Erdos132.IntegralReference.Page22.row479_consistent (by decide)
    Erdos132.NineProjective.Page34.row479_checked Erdos132.IntegralProjection.Page22.row479_checked
    align Erdos132.NineQuartetCensus.Page68.row479 Erdos132.NineQuartetCensus.Binding68.labels479 geometry counts Erdos132.NineQuartetCensus.Page68.row479_checked
    edges occupied hist circles free en f x inj (fun i=>(positive i).ne') pattern small
#print axioms row479_three

end Erdos132.NineQuartetCensus.Physical68
