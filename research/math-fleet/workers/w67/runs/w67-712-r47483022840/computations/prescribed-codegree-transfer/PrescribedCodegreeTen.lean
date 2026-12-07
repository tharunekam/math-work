import FleetHelpers.FinsetPhysicalModel
import FleetHelpers.PairStarRestoration

namespace FleetHelpers.PrescribedCodegreeTen
open Finset
open FleetHelpers.FinsetPhysicalModel
open FleetHelpers.PairStarRestoration

abbrev Family := Finset (Finset (Fin 10))

noncomputable def prescribed (c : Nat) : Nat :=
  Hypergraph.extremalNumber 10 3 (fun F => ¬F.ContainsCompleteHypergraph 3 4 ∧
    (coedges F (0 : Fin 10) 1).card=c)

theorem uncoveredUpper (F : Family) (a b : Fin 10) (ab : a≠b)
    (u : F.IsUniform 3) (free : ¬F.ContainsCompleteHypergraph 3 4) (absent : missing F a b) :
    F.card≤72 := by
  by_contra! larger
  obtain ⟨T,selected,ha,hb⟩ := tenPointPairCover F u free (by omega) a b ab
  exact absent T selected ha hb

theorem prescribedUpper (c : Nat) : prescribed c≤72+c := by
  classical
  unfold prescribed Hypergraph.extremalNumber
  apply Finset.sup_le
  intro F admitted
  obtain ⟨family,free,count⟩ := Finset.mem_filter.mp admitted
  have uniform : F.IsUniform 3 := fun _ hT => (mem_powersetCard.mp ((mem_powerset.mp family) hT)).2
  have bound := capPlusCodegree 72 uncoveredUpper F uniform free (0 : Fin 10) 1 (by decide)
  simpa [count] using bound

def ordinaryWords : List Nat := [21,22,25,26,28,37,38,41,42,44,69,70,73,74,76,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,769,770,772,776]
def restoredWords : List Nat := [19,35,67]
def witness (c : Nat) : Family := ((ordinaryWords++restoredWords.take c).map (decode 10)).toFinset

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem witnesses : ∀ c : Fin 4, (∀ e∈witness c.val,e.card=3) ∧
    (witness c.val).card=72+c.val ∧ (coedges (witness c.val) 0 1).card=c.val ∧
    witness c.val⊆witness 3 := by decide +kernel

theorem fullAvoids : ∀ Q∈(univ : Finset (Fin 10)).powersetCard 4,
    ¬ Q.powersetCard 3 ⊆ witness 3 := by decide +kernel

theorem sharp (c : Nat) (small : c≤3) : prescribed c=72+c := by
  apply Nat.le_antisymm (prescribedUpper c)
  have w := witnesses ⟨c,by omega⟩
  have safe : ¬(witness c).ContainsCompleteHypergraph 3 4 := by
    rintro ⟨Q,hQ,hsub⟩
    exact fullAvoids Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) (hsub.trans w.2.2.2)
  have allowed : witness c⊆(univ : Finset (Fin 10)).powersetCard 3 := by
    intro T hT
    exact mem_powersetCard.mpr ⟨subset_univ _,w.1 T hT⟩
  classical
  unfold prescribed Hypergraph.extremalNumber
  rw [←w.2.1]
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr allowed,safe,w.2.2.1⟩)

theorem unrestrictedLower : 75≤Hypergraph.cliqueExtremalNumber 10 3 4 := by
  classical
  have w := witnesses (3 : Fin 4)
  have safe : ¬(witness 3).ContainsCompleteHypergraph 3 4 := by
    rintro ⟨Q,hQ,sub⟩
    exact fullAvoids Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) sub
  have allowed : witness 3⊆(univ : Finset (Fin 10)).powersetCard 3 := by
    intro T hT
    exact mem_powersetCard.mpr ⟨subset_univ _,w.1 T hT⟩
  have card : (witness 3).card=75 := w.2.1
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  rw [←card]
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr allowed,safe⟩)

#print axioms uncoveredUpper
#print axioms prescribedUpper
#print axioms witnesses
#print axioms fullAvoids
#print axioms sharp
#print axioms unrestrictedLower
end FleetHelpers.PrescribedCodegreeTen
