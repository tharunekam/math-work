import FirstEight
import ThresholdCertified
import W402Final

namespace Erdos64.SmallWitness

open SimpleGraph

/-- A choice of allowed dyadic cycle lengths must work on every registered graph up to a given order. -/
def CoverThrough (bound : ℕ) (four eight sixteen : Prop) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ bound → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    (four ∧ cycleGraph 4 ⊑ G) ∨ (eight ∧ cycleGraph 8 ⊑ G) ∨ (sixteen ∧ cycleGraph 16 ⊑ G)

/-- The exact threshold at which each of the three permissible lengths first becomes indispensable. -/
theorem exact_dyadic_thresholds {bound : ℕ} (cap : bound ≤ 21) {A B C : Prop} :
    CoverThrough bound A B C ↔ (4 ≤ bound → A) ∧ (8 ≤ bound → B) ∧ (19 ≤ bound → C) := by
  have noAbove {n m : ℕ} {G : SimpleGraph (Fin n)} (large : n < m) : ¬ cycleGraph m ⊑ G := by
    intro copy
    have card : m ≤ n := by simpa only [Fintype.card_fin] using contained_order copy
    omega
  constructor
  · intro cover
    refine ⟨?_, ?_, ?_⟩
    · intro active
      have chosen := cover (Fin 4) witness4 ∅ (by decide) (by simpa only [Fintype.card_fin] using active)
        (by simp) (fun v => by rw [degree4]; decide) (fun v _ => (degree4 v).ge)
      rcases chosen with h | h | h
      · exact h.1
      · exact (noAbove (by decide : 4 < 8) h.2).elim
      · exact (noAbove (by decide : 4 < 16) h.2).elim
    · intro active
      obtain ⟨marks, few, floor, ordinary, noFour, _visible⟩ := first_order_for_eight.2
      have chosen := cover (Fin 8) firstEight marks (by decide) (by simpa only [Fintype.card_fin] using active)
        few floor ordinary
      rcases chosen with h | h | h
      · exact (noFour h.2).elim
      · exact h.1
      · exact (noAbove (by decide : 8 < 16) h.2).elim
    · intro active
      let marks : Finset (Fin 19) := {1,12}
      have ordinary (v : Fin 19) (outside : v ∉ marks) : 3 ≤ witness19.degree v := by
        have good := witness19_sharp.1 v
        have ne1 : v.val ≠ 1 := by
          intro eq
          have same : v = 1 := Fin.ext eq
          exact outside (by simp [marks,same])
        have ne12 : v.val ≠ 12 := by
          intro eq
          have same : v = 12 := Fin.ext eq
          exact outside (by simp [marks,same])
        by_contra! small
        have two : witness19.degree v = 2 := by omega
        exact (good.2.mp two).elim ne1 ne12
      have chosen := cover (Fin 19) witness19 marks (by decide) (by simpa only [Fintype.card_fin] using active)
        (by decide) (fun v => (witness19_sharp.1 v).1) ordinary
      rcases chosen with h | h | h
      · exact (witness19_sharp.2.1 h.2).elim
      · exact (witness19_sharp.2.2.1 h.2).elim
      · exact h.1
  · rintro ⟨four,eight,sixteen⟩ V _ G _ M many small few floor ordinary
    have full := W402.Final.bounded_two_defects V G M many (small.trans cap) few floor ordinary
    have useFour (copy : cycleGraph 4 ⊑ G) : A ∧ cycleGraph 4 ⊑ G :=
      ⟨four ((contained_order copy).trans small), copy⟩
    have useEight (copy : cycleGraph 8 ⊑ G) : B ∧ cycleGraph 8 ⊑ G :=
      ⟨eight ((contained_order copy).trans small), copy⟩
    rcases dyadic_as_three (small.trans cap) full with c4 | c8 | c16
    · exact Or.inl (useFour c4)
    · exact Or.inr (Or.inl (useEight c8))
    · by_cases active : 19 ≤ bound
      · exact Or.inr (Or.inr ⟨sixteen active, c16⟩)
      · have limit : Fintype.card V ≤ 18 := by omega
        rcases W402.ShortCycleBound.shorten_all_orders G M many limit few floor ordinary c16 with h | h
        · exact Or.inl (useFour h)
        · exact Or.inr (Or.inl (useEight h))

end Erdos64.SmallWitness

#print axioms Erdos64.SmallWitness.exact_dyadic_thresholds
