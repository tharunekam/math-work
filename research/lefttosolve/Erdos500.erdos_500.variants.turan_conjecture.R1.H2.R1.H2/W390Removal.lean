import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

/-! # Four-vertex restrictions and the edit budget for simultaneous removal -/

namespace W390

variable {V : Type*} [Fintype V] [DecidableEq V]

def singleFour (H : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 4).filter (fun S => (H.hypergraphInduce S).card = 1)

def goodOn (H : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ S ⊆ T, S.card = 4 → ¬ S.powersetCard 3 ⊆ H ∧ (H.hypergraphInduce S).card ≠ 1

def editCost (H G : Finset (Finset V)) : ℕ :=
  (H \ G).card + (G \ H).card

theorem mem_singleFour {H : Finset (Finset V)} {S : Finset V} :
    S ∈ singleFour H ↔ S.card = 4 ∧ (H.hypergraphInduce S).card = 1 := by
  simp [singleFour, Finset.mem_powersetCard]

theorem goodOn_mono {H : Finset (Finset V)} {T U : Finset V} (h : goodOn H U)
    (hTU : T ⊆ U) : goodOn H T := by
  intro S hST hS
  exact h S (hST.trans hTU) hS

theorem goodOn_univ_iff (H : Finset (Finset V)) :
    goodOn H Finset.univ ↔ ¬ H.ContainsCompleteHypergraph 3 4 ∧
      ∀ S : Finset V, S.card = 4 → (H.hypergraphInduce S).card ≠ 1 := by
  constructor
  · intro h
    constructor
    · rintro ⟨S, hS, hfull⟩
      exact (h S (Finset.subset_univ _) hS).1 hfull
    · intro S hS
      exact (h S (Finset.subset_univ _) hS).2
  · rintro ⟨hfree, hsingle⟩ S _ hS
    exact ⟨fun hfull => hfree ⟨S, hS, hfull⟩, hsingle S hS⟩

/-- On a tetrahedron-free input, every failing sample contains an actual one-edge four-set. -/
theorem bad_sample_iff {H : Finset (Finset V)} (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    (T : Finset V) : ¬ goodOn H T ↔ ∃ S ∈ singleFour H, S ⊆ T := by
  classical
  constructor
  · intro hbad
    by_contra hnone
    apply hbad
    intro S hST hS
    refine ⟨fun hfull => hfree ⟨S, hS, hfull⟩, ?_⟩
    intro hone
    exact hnone ⟨S, mem_singleFour.mpr ⟨hS, hone⟩, hST⟩
  · rintro ⟨S, hS, hST⟩ h
    obtain ⟨hcard, hone⟩ := mem_singleFour.mp hS
    exact (h S hST hcard).2 hone

theorem zero_bad_iff_good {H : Finset (Finset V)} (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    (singleFour H).card = 0 ↔ goodOn H Finset.univ := by
  classical
  constructor
  · intro hzero
    by_contra h
    obtain ⟨S, hS, _⟩ := (bad_sample_iff hfree _).mp h
    rw [Finset.card_eq_zero.mp hzero] at hS
    simp at hS
  · intro h
    by_contra hz
    obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    exact ((bad_sample_iff hfree _).mpr ⟨S, hS, Finset.subset_univ _⟩) h

theorem editCost_comm (H G : Finset (Finset V)) : editCost H G = editCost G H := by
  simp only [editCost, Nat.add_comm]

theorem editCost_self (H : Finset (Finset V)) : editCost H H = 0 := by
  simp [editCost]

end W390
