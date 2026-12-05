import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-!
This focused replay verifies the final argument of the W404 source. It takes
the conclusion of the 2,100-class enumeration as an explicit parameter.
The full stock run checks the enumeration itself as part of the submitted file.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1

def H3 : Prop := ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 10 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    10 < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 4) →
    (L.filter fun b => b.card = 4).card = 1 →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1

theorem criticalColoringFromCatalog (solve_h2k4 : ∀ (H : Finset (Finset (Fin 10))) (_size : ∀ A ∈ H, 2 ≤ A.card)
    (_linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 10)) (_hA0 : A0 ∈ H) (_cA0 : A0.card = 4)
    (_rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 3)
    (_first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 3 ≤ A1.card ∧ A1.card ≤ 3) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)),
    ∃ c : H → Fin 10, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro L hsize hlin _hcov _hcore _hcount _hlarge hle h4
  obtain ⟨A0, hA0⟩ := Finset.card_eq_one.mp h4
  have mem : A0 ∈ L.filter (fun b => b.card = 4) := hA0 ▸ Finset.mem_singleton_self A0
  obtain ⟨hA0L, cA0⟩ := Finset.mem_filter.mp mem
  have rest : ∀ A ∈ L, A ≠ A0 → 3 ≤ A.card → A.card ≤ 3 := by
    intro A hA ne _
    have h1 := hle A hA
    have h2 : A.card ≠ 4 := by
      intro h
      have m : A ∈ L.filter (fun b => b.card = 4) := Finset.mem_filter.mpr ⟨hA, h⟩
      rw [hA0, Finset.mem_singleton] at m
      exact ne m
    omega
  refine solve_h2k4 L hsize hlin A0 hA0L cA0 rest ?_
  by_cases h : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
  · obtain ⟨A1, h1, ne, big⟩ := h
    exact Or.inl ⟨A1, h1, ne, big, rest A1 h1 ne big⟩
  · refine Or.inr fun A hA ne => ?_
    by_contra hc
    exact h ⟨A, hA, ne, by omega⟩

#print axioms criticalColoringFromCatalog
