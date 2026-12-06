import MathlibWitnesses
import Mathlib.Data.Fintype.Card

namespace Erdos64.SmallWitness

open SimpleGraph

theorem contained_order {V : Type*} [Fintype V] {m : Nat} {G : SimpleGraph V}
    (contained : cycleGraph m ⊑ G) : m ≤ Fintype.card V := by
  obtain ⟨copy⟩ := contained
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective copy.toHom copy.injective

theorem dyadic_as_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (cap : Fintype.card V ≤ 21) (dyadic : ∃ k : Nat, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  obtain ⟨k, low, copy⟩ := dyadic
  have size := (contained_order copy).trans cap
  have below : k < 5 := by
    by_contra! high
    have tooLarge : 32 ≤ (2:Nat)^k := (Nat.pow_le_pow_right (by decide) high : (2:Nat)^5 ≤ 2^k)
    omega
  have alternatives : k=2 ∨ k=3 ∨ k=4 := by omega
  rcases alternatives with rfl | rfl | rfl
  · exact Or.inl copy
  · exact Or.inr (Or.inl copy)
  · exact Or.inr (Or.inr copy)

private def list4 : Nat → List Nat
  | 0 => [1,2,3]
  | 1 => [0,2,3]
  | 2 => [0,1,3]
  | 3 => [0,1,2]
  | _ => []

private theorem valid4 : validGraph list4 4 = true := by decide +kernel

def witness4 : SimpleGraph (Fin 4) := graphOfList list4 4 valid4

instance : DecidableRel witness4.Adj := graphOfListDecidable _ _ valid4

theorem degree4 (v : Fin 4) : witness4.degree v = 3 := by
  have all : ∀ u : Fin 4, (list4 u.val).length = 3 := by decide +kernel
  simpa only [witness4, degree_graphOfList] using all v

private def cycleLabel4 : Fin 4 → Fin 4 := ![0,1,2,3]

theorem has_cycle4 : cycleGraph 4 ⊑ witness4 := by
  have injective : ∀ i j : Fin 4, cycleLabel4 i = cycleLabel4 j → i = j := by decide +kernel
  have sends : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → witness4.Adj (cycleLabel4 i) (cycleLabel4 j) := by decide +kernel
  exact ⟨⟨⟨cycleLabel4, fun {i j} => sends i j⟩, fun {i j} => injective i j⟩⟩

private def list14 : Nat → List Nat
  | 0 => [7,11,13]
  | 1 => [7,8,12]
  | 2 => [8,9,13]
  | 3 => [7,9,10]
  | 4 => [8,10,11]
  | 5 => [9,11,12]
  | 6 => [10,12,13]
  | 7 => [0,1,3]
  | 8 => [1,2,4]
  | 9 => [2,3,5]
  | 10 => [3,4,6]
  | 11 => [0,4,5]
  | 12 => [1,5,6]
  | 13 => [0,2,6]
  | _ => []

private theorem valid14 : validGraph list14 14 = true := by decide +kernel

def witness14 : SimpleGraph (Fin 14) := graphOfList list14 14 valid14

instance : DecidableRel witness14.Adj := graphOfListDecidable _ _ valid14

theorem degree14 (v : Fin 14) : witness14.degree v = 3 := by
  have all : ∀ u : Fin 14, (list14 u.val).length = 3 := by decide +kernel
  simpa only [witness14, degree_graphOfList] using all v

private def cycleLabel14 : Fin 8 → Fin 14 := ![0,7,1,8,2,9,5,11]

theorem has_cycle8 : cycleGraph 8 ⊑ witness14 := by
  have injective : ∀ i j : Fin 8, cycleLabel14 i = cycleLabel14 j → i = j := by decide +kernel
  have sends : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → witness14.Adj (cycleLabel14 i) (cycleLabel14 j) := by decide +kernel
  exact ⟨⟨⟨cycleLabel14, fun {i j} => sends i j⟩, fun {i j} => injective i j⟩⟩

theorem no_square14 : ¬ cycleGraph 4 ⊑ witness14 := by
  intro copy
  have test : search list14 14 3 = false := by decide +kernel
  exact (by decide : false ≠ true) (test.symm.trans ((search_iff list14 14 3).mpr (route_of_copy4 _ _ valid14 copy)))

/-- Retain precisely the finite graph hypotheses of the registered two-exception step. -/
def PowerCover (four eight sixteen : Prop) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
    (∀ w, 2 ≤ G.degree w) → (∀ w ∉ M, 3 ≤ G.degree w) →
    (four ∧ cycleGraph 4 ⊑ G) ∨ (eight ∧ cycleGraph 8 ⊑ G) ∨ (sixteen ∧ cycleGraph 16 ⊑ G)

/-- Each of the three possible dyadic lengths is indispensable at the registered vertex bound. -/
theorem all_three_necessary {A B C : Prop} (cover : PowerCover A B C) : A ∧ B ∧ C := by
  have noLarge {n m : Nat} {G : SimpleGraph (Fin n)} (large : n < m) : ¬ cycleGraph m ⊑ G := by
    intro copy
    have card : m ≤ n := by simpa only [Fintype.card_fin] using contained_order copy
    omega
  have first := cover (Fin 4) witness4 ∅ (by decide) (by decide) (by simp)
    (fun v => by rw [degree4]; decide) (fun v _ => (degree4 v).ge)
  have second := cover (Fin 14) witness14 ∅ (by decide) (by decide) (by simp)
    (fun v => by rw [degree14]; decide) (fun v _ => (degree14 v).ge)
  let marks : Finset (Fin 19) := {1,12}
  have ordinary (v : Fin 19) (out : v ∉ marks) : 3 ≤ witness19.degree v := by
    have good := witness19_sharp.1 v
    have ne1 : v.val ≠ 1 := by
      intro eq
      have same : v = 1 := Fin.ext eq
      exact out (by simp [marks,same])
    have ne12 : v.val ≠ 12 := by
      intro eq
      have same : v = 12 := Fin.ext eq
      exact out (by simp [marks,same])
    by_contra! small
    have two : witness19.degree v = 2 := by omega
    exact (good.2.mp two).elim ne1 ne12
  have third := cover (Fin 19) witness19 marks (by decide) (by decide) (by decide)
    (fun v => (witness19_sharp.1 v).1) ordinary
  refine ⟨?_, ?_, ?_⟩
  · rcases first with h | h | h
    · exact h.1
    · exact (noLarge (by decide : 4 < 8) h.2).elim
    · exact (noLarge (by decide : 4 < 16) h.2).elim
  · rcases second with h | h | h
    · exact (no_square14 h.2).elim
    · exact h.1
    · exact (noLarge (by decide : 14 < 16) h.2).elim
  · rcases third with h | h | h
    · exact (witness19_sharp.2.1 h.2).elim
    · exact (witness19_sharp.2.2.1 h.2).elim
    · exact h.1

end Erdos64.SmallWitness

#print axioms Erdos64.SmallWitness.dyadic_as_three
#print axioms Erdos64.SmallWitness.all_three_necessary
