import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import FleetHelpers.ArbitraryPairCoverTen
import FleetHelpers.SignedDegreeSaturation

namespace FleetHelpers.FinsetPhysicalModel
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.ActualTenRestriction
open FleetHelpers.ArbitraryPairCoverTen
open FleetHelpers.SignedPairRestriction
open Finset

def decode (n t : Nat) : Finset (Fin n) :=
  univ.filter (fun i => vertex i.val t=true)
def mark {n : Nat} (F : Finset (Finset (Fin n))) (t : Nat) : Bool := decide (decode n t∈F)
def dictionary (n : Nat) : List (Finset (Fin n)) := (masks n 3).map (decode n)

def diagram (n : Nat) : Bool :=
  decide (dictionary n).Nodup &&
  decide ((dictionary n).toFinset=(univ : Finset (Fin n)).powersetCard 3) &&
  every (fun q => decide ((decode n q).card=4 ∧
    ((faces n q).map (decode n)).toFinset=(decode n q).powersetCard 3)) (masks n 4)

structure Coding (n : Nat) : Prop where
  unique : (dictionary n).Nodup
  exhaustive : (dictionary n).toFinset=(univ : Finset (Fin n)).powersetCard 3
  quadruples : ∀ q∈masks n 4, (decode n q).card=4 ∧
    ((faces n q).map (decode n)).toFinset=(decode n q).powersetCard 3

theorem fromDiagram {n : Nat} (h : diagram n=true) : Coding n := by
  have data : (dictionary n).Nodup ∧ (dictionary n).toFinset=(univ : Finset (Fin n)).powersetCard 3 ∧
      every (fun q => decide ((decode n q).card=4 ∧
      ((faces n q).map (decode n)).toFinset=(decode n q).powersetCard 3)) (masks n 4)=true := by
    simpa [diagram,and_assoc] using h
  exact ⟨data.1,data.2.1,fun _ hq => of_decide_eq_true (everyMem data.2.2 hq)⟩

private theorem filterVia {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.filter (fun x => p (f x))).map f=(xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h:p (f x) <;> simp [h,ih]

theorem uniformCount {n : Nat} (dict : Coding n) (F : Finset (Finset (Fin n))) (uniform : F.IsUniform 3) :
    edgeCount n (mark F)=F.card := by
  have contains : F⊆(dictionary n).toFinset := by
    intro e he
    rw [dict.exhaustive]
    exact mem_powersetCard.mpr ⟨subset_univ _,uniform e he⟩
  let select := fun e : Finset (Fin n) => decide (e∈F)
  have exactSelection : ((dictionary n).filter select).toFinset=F := by
    ext e
    simp only [List.mem_toFinset,List.mem_filter,select,decide_eq_true_eq]
    exact ⟨And.right,fun he => ⟨List.mem_toFinset.mp (contains he),he⟩⟩
  have mapEq := filterVia (masks n 3) (decode n) select
  have len := congrArg List.length mapEq
  have card := List.toFinset_card_of_nodup (dict.unique.filter select)
  rw [exactSelection] at card
  rw [edgeCountSelected]
  change ((masks n 3).filter (fun t => select (decode n t))).length=F.card
  rw [List.length_map] at len
  exact len.trans card.symm

theorem ordinaryFamily {n : Nat} (dict : Coding n) (F : Finset (Finset (Fin n)))
    (safe : ¬F.ContainsCompleteHypergraph 3 4) : Ordinary n (mark F) := by
  classical
  intro q hq
  have facts := dict.quadruples q hq
  have missing : ¬ (decode n q).powersetCard 3 ⊆ F := fun sub => safe ⟨decode n q,facts.1,sub⟩
  obtain ⟨e,he,off⟩ : ∃ e∈(decode n q).powersetCard 3, e∉F := by
    by_contra h
    apply missing
    intro e he
    by_contra no
    exact h ⟨e,he,no⟩
  rw [←facts.2] at he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact ⟨t,ht,by simp [mark,off]⟩

theorem selectedFilter {n : Nat} (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Bool) :
    mark (F.filter (fun e => p e=true))=fun t => mark F t && p (decode n t) := by
  funext t
  by_cases he : decode n t∈F <;> cases h:p (decode n t) <;> simp [mark,he,h]

theorem filteredCount {n : Nat} (dict : Coding n) (F : Finset (Finset (Fin n))) (uniform : F.IsUniform 3)
    (p : Finset (Fin n) → Bool) :
    edgeCount n (fun t => mark F t && p (decode n t))=(F.filter (fun e => p e=true)).card := by
  rw [←selectedFilter]
  exact uniformCount dict _ (fun e he => uniform e (Finset.mem_filter.mp he).1)

theorem member {n : Nat} (i : Fin n) (t : Nat) : decide (i∈decode n t)=vertex i.val t := by
  cases h : vertex i.val t <;> simp [decode,h]

set_option maxHeartbeats 200000000
set_option maxRecDepth 80000

theorem coding10 : Coding 10 := fromDiagram (by decide +kernel)

def readsPair (n : Nat) : Bool := every (fun t => decide (∀ i j : Fin n,
  (t &&& marks i.val j.val)=marks i.val j.val → i∈decode n t ∧ j∈decode n t)) (masks n 3)
theorem pairs10 : readsPair 10=true := by decide +kernel

theorem tenPointPairCover (F : Finset (Finset (Fin 10))) (uniform : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (large : 73≤F.card) (a b : Fin 10) (ab : a≠b) :
    ∃ e∈F, a∈e ∧ b∈e := by
  have count := uniformCount coding10 F uniform
  obtain ⟨t,ht,pair,selected⟩ := everyPairCovered (mark F) (ordinaryFamily coding10 F safe) (by omega) a b ab
  have has : ∀ i j : Fin 10,(t &&& marks i.val j.val)=marks i.val j.val → i∈decode 10 t ∧ j∈decode 10 t :=
    of_decide_eq_true (everyMem pairs10 ht)
  exact ⟨decode 10 t,of_decide_eq_true selected,has a b pair⟩

#print axioms fromDiagram
#print axioms uniformCount
#print axioms ordinaryFamily
#print axioms filteredCount
#print axioms tenPointPairCover
end FleetHelpers.FinsetPhysicalModel
