prelude
import Init.Classical
import Init.RCases
import Init.ByCases
import Init.Omega
import Init.Data.Vector.Basic
import W868Draft.NonfoldData

namespace W868.SmallestNonfold.Nineteen

open W868.SmallestNonfold.Data (face)

def chosen (i : Fin 19) : Fin 22 :=
  (⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20], rfl⟩ : Vector (Fin 22) 19).get i

def Triangle (a b c : Fin 29) : Prop := ∃ i, face (chosen i) = (a,b,c)

private def mark (q x : Fin 3) : Nat := if q = x then 1 else 0

private theorem count_once : ∀ a b c q : Fin 3, a ≠ b ∧ b ≠ c ∧ c ≠ a →
    mark q a + mark q b + mark q c = 1 := by decide

private theorem absent : ∀ a b c : Fin 3, ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    ∃ q, mark q a = 0 ∧ mark q b = 0 ∧ mark q c = 0 := by decide

theorem noThreeColoring :
    ¬ ∃ f : Fin 29 → Fin 3, ∀ a b c, Triangle a b c →
      f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a := by
  rintro ⟨f,h⟩
  apply W868.SmallestNonfold.Data.noThreeColoring
  refine ⟨f,?_⟩
  have counted (q : Fin 3) (j : Fin 19) :
      mark q (f (face (chosen j)).1) + mark q (f (face (chosen j)).2.1) +
        mark q (f (face (chosen j)).2.2) = 1 :=
    count_once _ _ _ q (h _ _ _ ⟨j,rfl⟩)
  have recovered17 : f 17 ≠ f 28 ∧ f 28 ≠ f 18 ∧ f 18 ≠ f 17 := by
    apply Classical.byContradiction
    intro notRainbow
    obtain ⟨q,ha,hb,hc⟩ := absent (f 17) (f 28) (f 18) notRainbow
    have eq0 : mark q (f 0) + mark q (f 16) + mark q (f 1) = 1 := counted q 0
    have eq1 : mark q (f 0) + mark q (f 18) + mark q (f 3) = 1 := counted q 1
    have eq2 : mark q (f 1) + mark q (f 23) + mark q (f 2) = 1 := counted q 2
    have eq3 : mark q (f 2) + mark q (f 27) + mark q (f 3) = 1 := counted q 3
    have eq8 : mark q (f 8) + mark q (f 23) + mark q (f 9) = 1 := counted q 8
    have eq9 : mark q (f 8) + mark q (f 24) + mark q (f 10) = 1 := counted q 9
    have eq10 : mark q (f 9) + mark q (f 27) + mark q (f 11) = 1 := counted q 10
    have eq11 : mark q (f 10) + mark q (f 28) + mark q (f 11) = 1 := counted q 11
    have eq16 : mark q (f 16) + mark q (f 24) + mark q (f 17) = 1 := counted q 16
    omega
  have recovered19 : f 20 ≠ f 28 ∧ f 28 ≠ f 21 ∧ f 21 ≠ f 20 := by
    apply Classical.byContradiction
    intro notRainbow
    obtain ⟨q,ha,hb,hc⟩ := absent (f 20) (f 28) (f 21) notRainbow
    have eq4 : mark q (f 4) + mark q (f 19) + mark q (f 5) = 1 := counted q 4
    have eq5 : mark q (f 4) + mark q (f 21) + mark q (f 7) = 1 := counted q 5
    have eq6 : mark q (f 5) + mark q (f 25) + mark q (f 6) = 1 := counted q 6
    have eq7 : mark q (f 6) + mark q (f 27) + mark q (f 7) = 1 := counted q 7
    have eq12 : mark q (f 12) + mark q (f 25) + mark q (f 13) = 1 := counted q 12
    have eq13 : mark q (f 12) + mark q (f 26) + mark q (f 14) = 1 := counted q 13
    have eq14 : mark q (f 13) + mark q (f 27) + mark q (f 15) = 1 := counted q 14
    have eq15 : mark q (f 14) + mark q (f 28) + mark q (f 15) = 1 := counted q 15
    have eq18 : mark q (f 19) + mark q (f 26) + mark q (f 20) = 1 := counted q 17
    omega
  have recovered21 : f 22 ≠ f 26 ∧ f 26 ≠ f 24 ∧ f 24 ≠ f 22 := by
    apply Classical.byContradiction
    intro notRainbow
    obtain ⟨q,ha,hb,hc⟩ := absent (f 22) (f 26) (f 24) notRainbow
    have eq8 : mark q (f 8) + mark q (f 23) + mark q (f 9) = 1 := counted q 8
    have eq9 : mark q (f 8) + mark q (f 24) + mark q (f 10) = 1 := counted q 9
    have eq10 : mark q (f 9) + mark q (f 27) + mark q (f 11) = 1 := counted q 10
    have eq11 : mark q (f 10) + mark q (f 28) + mark q (f 11) = 1 := counted q 11
    have eq12 : mark q (f 12) + mark q (f 25) + mark q (f 13) = 1 := counted q 12
    have eq13 : mark q (f 12) + mark q (f 26) + mark q (f 14) = 1 := counted q 13
    have eq14 : mark q (f 13) + mark q (f 27) + mark q (f 15) = 1 := counted q 14
    have eq15 : mark q (f 14) + mark q (f 28) + mark q (f 15) = 1 := counted q 15
    have eq20 : mark q (f 22) + mark q (f 25) + mark q (f 23) = 1 := counted q 18
    omega
  have positions : ∀ i : Fin 22, i = 17 ∨ i = 19 ∨ i = 21 ∨ ∃ j, chosen j = i := by decide
  rintro a b c ⟨i,hi⟩
  have good : f (face i).1 ≠ f (face i).2.1 ∧ f (face i).2.1 ≠ f (face i).2.2 ∧
      f (face i).2.2 ≠ f (face i).1 := by
    rcases positions i with p17 | p19 | p21 | ⟨j,hj⟩
    · subst i
      exact recovered17
    · subst i
      exact recovered19
    · subst i
      exact recovered21
    · rw [← hj]
      exact h _ _ _ ⟨j,rfl⟩
  rw [hi] at good
  exact good

/-- The same host certifies each of the nineteen selected faces. -/
theorem triangle_subset {a b c : Fin 29} (t : Triangle a b c) :
    W868.SmallestNonfold.Data.Triangle a b c := by
  obtain ⟨i,e⟩ := t
  exact ⟨chosen i,e⟩

end W868.SmallestNonfold.Nineteen

#print axioms W868.SmallestNonfold.Nineteen.noThreeColoring
#print axioms W868.SmallestNonfold.Nineteen.triangle_subset
