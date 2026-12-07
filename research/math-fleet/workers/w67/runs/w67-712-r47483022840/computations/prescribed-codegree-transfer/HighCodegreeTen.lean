import FleetHelpers.PrescribedCodegreeTen
import FleetHelpers.FullMarkedPairTen
import FleetHelpers.OrderTen

namespace FleetHelpers.HighCodegreeTen
open Finset
open FleetHelpers.PrescribedCodegreeTen
open FleetHelpers.PairStarRestoration
open FleetHelpers.FinsetPhysicalModel
open FleetHelpers.SignedPairRestriction

def upperValue (i : Fin 5) : Nat := if i.val<3 then 75 else if i.val=3 then 74 else 72

def words (i : Fin 5) : List Nat := match i.val with
  | 0 => [7,11,19,35,69,70,73,74,76,81,82,84,88,97,98,100,104,112,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,385,386,517,518,521,522,529,530,545,546,580,584,592,608,644,648,656,672,704,772,776,784,800,832,896]
  | 1 => [35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,98,131,133,134,137,138,140,145,146,148,152,162,194,259,262,266,274,289,292,296,304,321,324,328,336,352,385,388,392,400,416,448,515,518,522,530,545,548,552,560,577,580,584,592,608,641,644,648,656,672,704,769,772,776,784]
  | 2 => [7,11,14,19,22,26,37,41,44,49,52,56,69,73,76,81,84,88,131,134,138,146,161,162,164,168,176,193,194,196,200,208,224,259,262,266,274,289,290,292,296,304,321,322,324,328,336,352,385,388,392,400,515,518,522,530,545,546,548,552,560,577,578,580,584,592,608,641,644,648,656,769,772,776,784]
  | 3 => [7,11,14,19,21,25,28,35,37,41,44,50,52,67,69,74,76,81,88,97,104,112,133,134,137,138,146,148,152,162,164,168,193,194,208,224,259,262,266,273,276,280,289,292,296,322,324,336,352,385,388,392,448,515,518,522,529,532,536,545,552,560,577,580,584,641,642,656,672,770,784,800,832,896]
  | 4 => [7,11,13,19,22,26,35,38,42,44,49,52,56,67,70,74,76,81,84,88,97,100,131,134,137,140,145,148,162,168,176,194,200,208,224,259,262,265,268,274,280,289,292,304,321,324,336,386,392,416,448,515,518,522,530,545,548,552,560,577,580,584,592,641,644,672,704,769,772,776,784,896]
  | _ => []

def exampleFamily (i : Fin 5) : Family := ((words i).map (decode 10)).toFinset

set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
theorem allWitnesses : ∀ i : Fin 5, (∀ T∈exampleFamily i,T.card=3) ∧
    (exampleFamily i).card=upperValue i ∧ (coedges (exampleFamily i) 0 1).card=4+i.val ∧
    (∀ Q∈(univ : Finset (Fin 10)).powersetCard 4, ¬Q.powersetCard 3⊆exampleFamily i) := by decide +kernel

theorem lower (i : Fin 5) : upperValue i≤prescribed (4+i.val) := by
  classical
  have w := allWitnesses i
  have safe : ¬(exampleFamily i).ContainsCompleteHypergraph 3 4 := by
    rintro ⟨Q,q4,sub⟩
    exact w.2.2.2 Q (mem_powersetCard.mpr ⟨subset_univ _,q4⟩) sub
  have admiss : exampleFamily i⊆(univ : Finset (Fin 10)).powersetCard 3 := fun T hT =>
    mem_powersetCard.mpr ⟨subset_univ _,w.1 T hT⟩
  unfold prescribed Hypergraph.extremalNumber
  rw [←w.2.1]
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr admiss,safe,w.2.2.1⟩)

theorem belowOrdinary (c : Nat) : prescribed c≤Hypergraph.cliqueExtremalNumber 10 3 4 := by
  classical
  unfold prescribed Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply sup_le
  intro H hH
  obtain ⟨ss,safe,_⟩ := mem_filter.mp hH
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨ss,safe⟩)

theorem plateau (c : Nat) (low : 4≤c) (high : c≤6) : prescribed c=75 := by
  have a := (belowOrdinary c).trans FleetHelpers.extremal_ten_upper
  let i : Fin 5 := ⟨c-4,by omega⟩
  have b := lower i
  have v : i.val<3 := by dsimp [i]; omega
  have eq : 4+i.val=c := by dsimp [i]; omega
  rw [eq] at b
  apply Nat.le_antisymm a
  simpa [upperValue,v] using b

theorem fullPairBound (F : Family) (uniform : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (marked : (coedges F 0 1).card=8) : F.card≤72 := by
  have reduced := filteredCount coding10 F uniform (fun T => decide ((0 : Fin 10)∈T) && decide ((1 : Fin 10)∈T))
  have q : pairCount 10 0 1 (mark F)=(coedges F 0 1).card := by
    simpa [pairCount,coedges,member,Bool.and_assoc] using reduced
  have v := FleetHelpers.FullMarkedPairTen.bound (mark F) (ordinaryFamily coding10 F safe) (q.trans marked)
  simpa [uniformCount coding10 F uniform] using v

theorem completeStar : prescribed 8=72 := by
  classical
  have lowerBound : 72≤prescribed 8 := lower (4 : Fin 5)
  apply Nat.le_antisymm _ lowerBound
  unfold prescribed Hypergraph.extremalNumber
  apply sup_le
  intro F hF
  obtain ⟨ss,safe,mark⟩ := mem_filter.mp hF
  have u : F.IsUniform 3 := fun _ hT => (mem_powersetCard.mp ((mem_powerset.mp ss) hT)).2
  exact fullPairBound _ u safe mark

#print axioms allWitnesses
#print axioms lower
#print axioms plateau
#print axioms fullPairBound
#print axioms completeStar
end FleetHelpers.HighCodegreeTen
