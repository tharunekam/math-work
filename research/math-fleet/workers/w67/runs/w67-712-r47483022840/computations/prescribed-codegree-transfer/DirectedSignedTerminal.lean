import FleetHelpers.FinsetSignedTerminal
import FleetHelpers.UniformForks
import FleetHelpers.ElevenHoleTransfer

namespace FleetHelpers.DirectedSignedTerminal
open Finset
open FleetHelpers.UniformForks
open FleetHelpers.FinsetSignedTerminal
open FleetHelpers.ElevenHoleTransfer

variable {V : Type*} [Fintype V] [DecidableEq V]

def unassigned (F : Finset (Finset V)) (arc : V → V → Bool) : Finset (Finset V) :=
  (univ.powersetCard 3) \ (F ∪ (forks arc).image vertices)

theorem holeUniform (F : Finset (Finset V)) (arc : V → V → Bool) : (unassigned F arc).IsUniform 3 := by
  intro e he
  exact (mem_powersetCard.mp (mem_sdiff.mp he).1).2

theorem separate (F : Finset (Finset V)) (arc : V → V → Bool) : Disjoint F (unassigned F arc) := by
  apply Finset.disjoint_left.mpr
  intro e he eh
  exact (mem_sdiff.mp eh).2 (mem_union_left _ he)

theorem oneInduced (F : Finset (Finset (Fin 13))) (i : Fin 13) :
    eraseOne F i=induced F (univ.erase i) := by
  ext T
  simp only [eraseOne,induced,mem_filter]
  constructor
  · rintro ⟨h,hi⟩
    exact ⟨h,fun x hx => mem_erase.mpr ⟨fun eq => hi (eq ▸ hx),mem_univ _⟩⟩
  · rintro ⟨h,s⟩
    exact ⟨h,fun hi => (mem_erase.mp (s hi)).1 rfl⟩

theorem twoInduced (F : Finset (Finset (Fin 13))) (i j : Fin 13) :
    eraseTwo F i j=induced F ((univ.erase i).erase j) := by
  ext T
  simp only [eraseTwo,induced,mem_filter]
  constructor
  · rintro ⟨h,hi,hj⟩
    exact ⟨h,fun x hx => mem_erase.mpr ⟨fun eq => hj (eq ▸ hx),
      mem_erase.mpr ⟨fun eq => hi (eq ▸ hx),mem_univ _⟩⟩⟩
  · rintro ⟨h,s⟩
    exact ⟨h,fun hi => (mem_erase.mp (mem_erase.mp (s hi)).2).1 rfl,
      fun hj => (mem_erase.mp (s hj)).1 rfl⟩

theorem directedTerminal (F : Finset (Finset (Fin 13))) (arc : Fin 13 → Fin 13 → Bool)
    (uniform : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (mass : difference F (unassigned F arc)=161)
    (twelve : ∀ S : Finset (Fin 13), S.card=12 →
      difference (induced F S) (induced (unassigned F arc) S)≤124)
    (eleven : ∀ S : Finset (Fin 13), S.card=11 →
      difference (induced F S) (induced (unassigned F arc) S)≤93)
    (a : 38≤difference (atPoint F 0) (atPoint (unassigned F arc) 0))
    (b : 38≤difference (atPoint F 1) (atPoint (unassigned F arc) 1))
    (one : (atPoint (unassigned F arc) 0).card≤1) (ten : 10≤(unassigned F arc).card)
    (shared : common∈unassigned F arc)
    (x : (atPoint (unassigned F arc) 10).card≤2)
    (y : (atPoint (unassigned F arc) 11).card≤3)
    (z : (atPoint (unassigned F arc) 12).card≤3) : False := by
  apply thirteenPointTerminal F (unassigned F arc) uniform (holeUniform F arc) safe (separate F arc) mass
  · intro i
    rw [oneInduced,oneInduced]
    exact twelve _ (by simp)
  · intro i j neq
    rw [twoInduced,twoInduced]
    apply eleven
    have hj : j∈(univ : Finset (Fin 13)).erase i := by simp [Ne.symm neq]
    rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ i)] <;> decide
  · exact a
  · exact b
  · exact one
  · exact ten
  · exact shared
  · exact x
  · exact y
  · exact z

#print axioms holeUniform
#print axioms separate
#print axioms oneInduced
#print axioms twoInduced
#print axioms directedTerminal
end FleetHelpers.DirectedSignedTerminal
