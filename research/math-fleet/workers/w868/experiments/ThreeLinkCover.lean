import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.ThreeLinkCover

/-- A chart containing three members of a four-clique must include its own root. -/
def Thin (A : Fin 4 → Prop) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → A a → A b → A c → False

private theorem no_two_thin {A B C : Fin 4 → Prop}
    (missing : ∃ a, ¬ A a) (hB : Thin B) (hC : Thin C)
    (cover : ∀ a b, a ≠ b → (A a ∧ A b) ∨ (B a ∧ B b) ∨ (C a ∧ C b)) : False := by
  obtain ⟨x,hx⟩ := missing
  let s : Fin 3 ↪ Fin 4 := x.succAboveEmb
  have h (i : Fin 3) : (B x ∧ B (s i)) ∨ (C x ∧ C (s i)) :=
    (cover x (s i) (Fin.ne_succAbove x i)).resolve_left (fun z => hx z.1)
  have atMost (D : Fin 4 → Prop) (thin : Thin D) (i j : Fin 3) (ij : i ≠ j)
      (a : D x ∧ D (s i)) (b : D x ∧ D (s j)) : False :=
    thin x (s i) (s j) (Fin.ne_succAbove x i) (Fin.ne_succAbove x j)
      (fun eq => ij (s.injective eq)) a.1 a.2 b.2
  rcases h 0 with b0 | c0 <;> rcases h 1 with b1 | c1 <;> rcases h 2 with b2 | c2 <;>
    first | exact atMost B hB 0 1 (by decide) b0 b1
          | exact atMost B hB 0 2 (by decide) b0 b2
          | exact atMost B hB 1 2 (by decide) b1 b2
          | exact atMost C hC 0 1 (by decide) c0 c1
          | exact atMost C hC 0 2 (by decide) c0 c2
          | exact atMost C hC 1 2 (by decide) c1 c2

/-- No four vertices can have all six pairs jointly supported by the three
charts of an ordered root triangle. An absent root leaves a triangle-free
open link. The top root occurs only in its own chart. -/
theorem no_four_pattern (M : Fin 3 → Fin 4 → Prop) (r : Fin 3 → Fin 4 → Prop)
    (cover : ∀ a b, a ≠ b → ∃ i, M i a ∧ M i b)
    (missing : ∀ i, ∃ a, ¬ M i a)
    (link : ∀ i, (∀ a, ¬ r i a) → Thin (M i))
    (own : ∀ i a, r i a → M i a)
    (topOnly : ∀ a, r 2 a → ¬ M 0 a ∧ ¬ M 1 a)
    (past01 : ∀ a, r 0 a → M 1 a)
    (past02 : ∀ a, r 0 a → M 2 a)
    (past12 : ∀ a, r 1 a → M 2 a)
    (diff : ∀ a, r 0 a → ¬ r 1 a) : False := by
  classical
  have triple (a b : Fin 4) (ne : a ≠ b) :
      (M 0 a ∧ M 0 b) ∨ (M 1 a ∧ M 1 b) ∨ (M 2 a ∧ M 2 b) := by
    obtain ⟨i,hi⟩ := cover a b ne
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have noTop (a : Fin 4) (ar : r 2 a) : False := by
    obtain ⟨b,hb⟩ := missing 2
    by_cases eq : a = b
    · exact hb (eq ▸ (own 2 a ar))
    rcases triple a b eq with e|e|e
    · exact (topOnly a ar).1 e.1
    · exact (topOnly a ar).2 e.1
    · exact hb e.2
  have thin2 := link 2 noTop
  by_cases h0 : ∃ a, r 0 a
  · by_cases h1 : ∃ b, r 1 b
    · obtain ⟨a,ha⟩ := h0
      obtain ⟨b,hb⟩ := h1
      have ne : a ≠ b := fun e => diff a ha (e.symm ▸ hb)
      have contained (z : Fin 4) (hz : M 2 z) : M 1 z := by
        by_cases za : z = a
        · simpa only [za] using past01 a ha
        by_cases zb : z = b
        · simpa only [zb] using own 1 b hb
        exact (thin2 a b z ne (Ne.symm za) (Ne.symm zb)
          (past02 a ha) (past12 b hb) hz).elim
      obtain ⟨x,hx⟩ := missing 0
      obtain ⟨y,hy⟩ := missing 1
      by_cases eq : x = y
      · subst y
        rcases triple x (x.succAbove 0) (Fin.ne_succAbove x 0) with e|e|e
        · exact hx e.1
        · exact hy e.1
        · exact hy (contained x e.1)
      · rcases triple x y eq with e|e|e
        · exact hx e.1
        · exact hy e.2
        · exact hy (contained y e.2)
    · exact no_two_thin (missing 0) (link 1 (fun a h => h1 ⟨a,h⟩)) thin2 triple
  · apply no_two_thin (missing 1) (link 0 (fun a h => h0 ⟨a,h⟩)) thin2
    intro a b ne
    rcases triple a b ne with e|e|e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e)

end W868.ThreeLinkCover

#print axioms W868.ThreeLinkCover.no_four_pattern
