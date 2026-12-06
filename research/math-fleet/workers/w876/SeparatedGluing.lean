import Init

/-!
# Joining an old Sidon set to one new block

The three hypotheses express an ordinary gap, disjoint positive internal
differences, and exclusion of an old plus a new mark from the new pair sums.
These are exactly the separations verified in the Singer gluing construction.
-/

namespace SidonGluing

def Sidon (S : Nat → Prop) : Prop :=
  ∀ a b c d, S a → S b → S c → S d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem sidon_union (O B : Nat → Prop) (old : Sidon O) (block : Sidon B)
    (gap : ∀ a b u, O a → O b → B u → a + b < u)
    (differences : ∀ a b u v, O a → O b → B u → B v → b < a → v < u →
      a - b ≠ u - v)
    (triple : ∀ a b u v, O a → B b → B u → B v → a + b ≠ u + v) :
    Sidon (fun n => O n ∨ B n) := by
  have cross {a b c d : Nat} (ha : O a) (hb : B b) (hc : O c) (hd : B d)
      (h : a + b = c + d) : a = c ∧ b = d := by
    by_cases hac : a = c
    · exact ⟨hac, by omega⟩
    · by_cases hlt : a < c
      · have hbad := differences c a b d hc ha hb hd hlt (by omega)
        omega
      · have hbad := differences a c d b ha hc hd hb (by omega) (by omega)
        omega
  intro a b c d ha hb hc hd hs
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact old a b c d ha hb hc hd hs
  · have := gap a b d ha hb hd
    omega
  · have := gap a b c ha hb hc
    omega
  · have := gap a b c ha hb hc
    omega
  · have := gap c d b hc hd hb
    omega
  · exact Or.inl (cross ha hb hc hd hs)
  · exact Or.inr (cross ha hb hd hc (by omega))
  · exact (triple a b c d ha hb hc hd hs).elim
  · have := gap c d a hc hd ha
    omega
  · obtain ⟨hbc, had⟩ := cross hb ha hc hd (by omega)
    exact Or.inr ⟨had, hbc⟩
  · obtain ⟨hbd, hac⟩ := cross hb ha hd hc (by omega)
    exact Or.inl ⟨hac, hbd⟩
  · exact (triple b a c d hb ha hc hd (by omega)).elim
  · have := gap c d a hc hd ha
    omega
  · exact (triple c d a b hc hd ha hb hs.symm).elim
  · exact (triple d c a b hd hc ha hb (by omega)).elim
  · exact block a b c d ha hb hc hd hs

theorem sidon_increasing_union (S : Nat → Nat → Prop)
    (hS : ∀ i, Sidon (S i)) (increasing : ∀ i j, i ≤ j → ∀ n, S i n → S j n) :
    Sidon (fun n => ∃ i, S i n) := by
  rintro a b c d ⟨i, ha⟩ ⟨j, hb⟩ ⟨k, hc⟩ ⟨l, hd⟩ hsum
  let t := max (max i j) (max k l)
  apply hS t a b c d
  · exact increasing i t (by dsimp [t]; omega) a ha
  · exact increasing j t (by dsimp [t]; omega) b hb
  · exact increasing k t (by dsimp [t]; omega) c hc
  · exact increasing l t (by dsimp [t]; omega) d hd
  · exact hsum

end SidonGluing
