prelude
import Init.ByCases
import Init.Classical
import Init.RCases
import Init.TacticsExtra

namespace W868.SquareListExtension

universe u
variable {α : Type u}

def HasTwo (L : α → Prop) : Prop := ∃ a b, L a ∧ L b ∧ a ≠ b

def HasThree (L : α → Prop) : Prop :=
  ∃ a b c, L a ∧ L b ∧ L c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem skip_one {L : α → Prop} (h : HasTwo L) (x : α) :
    ∃ a, L a ∧ a ≠ x := by
  obtain ⟨a, b, ha, hb, ab⟩ := h
  by_cases ax : a = x
  · subst x
    exact ⟨b, hb, ab.symm⟩
  · exact ⟨a, ha, ax⟩

private theorem skip_two {L : α → Prop} (h : HasThree L) (x y : α) :
    ∃ a, L a ∧ a ≠ x ∧ a ≠ y := by
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := h
  by_cases ax : a = x
  · subst x
    by_cases by' : b = y
    · subst y
      exact ⟨c, hc, ac.symm, bc.symm⟩
    · exact ⟨b, hb, ab.symm, by'⟩
  · by_cases ay : a = y
    · subst y
      by_cases bx : b = x
      · subst x
        exact ⟨c, hc, bc.symm, ac.symm⟩
      · exact ⟨b, hb, bx, ab.symm⟩
    · exact ⟨a, ha, ax, ay⟩

/-- A proper list-colouring of the four-cycle in cyclic order. -/
structure Square (A B C D : α → Prop) where
  a : α
  b : α
  c : α
  d : α
  inA : A a
  inB : B b
  inC : C c
  inD : D d
  ab : a ≠ b
  bc : b ≠ c
  cd : c ≠ d
  da : d ≠ a

private def Square.rotate {A B C D : α → Prop} (s : Square A B C D) : Square B C D A :=
  ⟨s.b, s.c, s.d, s.a, s.inB, s.inC, s.inD, s.inA, s.bc, s.cd, s.da, s.ab⟩

private theorem forced_inclusion {A B C D : α → Prop}
    (b2 : HasTwo B) (c2 : HasTwo C) (d2 : HasTwo D)
    (fail : ¬ Nonempty (Square A B C D)) : ∀ a, A a → D a := by
  intro a ha
  apply Classical.byContradiction
  intro missing
  obtain ⟨b, hb, ba⟩ := skip_one b2 a
  obtain ⟨c, hc, cb⟩ := skip_one c2 b
  obtain ⟨d, hd, dc⟩ := skip_one d2 c
  exact fail ⟨⟨a, b, c, d, ha, hb, hc, hd, ba.symm, cb.symm, dc.symm,
    fun e => missing (e ▸ hd)⟩⟩

/-- Any four lists containing at least two colours each colour an induced square. -/
theorem colour_square {A B C D : α → Prop} (a2 : HasTwo A) (b2 : HasTwo B)
    (c2 : HasTwo C) (d2 : HasTwo D) : Nonempty (Square A B C D) := by
  apply Classical.byContradiction
  intro fail
  have ad := forced_inclusion b2 c2 d2 fail
  have dc := forced_inclusion a2 b2 c2 (fun ⟨s⟩ => fail ⟨s.rotate⟩)
  have cb := forced_inclusion d2 a2 b2 (fun ⟨s⟩ => fail ⟨s.rotate.rotate⟩)
  obtain ⟨a, b, ha, hb, ab⟩ := a2
  exact fail ⟨⟨a, b, a, b, ha, cb _ (dc _ (ad _ hb)), dc _ (ad _ ha), ad _ hb,
    ab, ab.symm, ab, ab.symm⟩⟩

/-- Add the diagonal between the first and third vertices. Lists of sizes
at least three there and at least two at the other two vertices suffice. -/
theorem colour_diamond {A B C D : α → Prop} (a3 : HasThree A) (b2 : HasTwo B)
    (c3 : HasThree C) (d2 : HasTwo D) : ∃ s : Square A B C D, s.a ≠ s.c := by
  by_cases sub : ∀ a, A a → B a
  · obtain ⟨d, _, hd, _, _⟩ := d2
    obtain ⟨a, ha, ad, _⟩ := skip_two a3 d d
    obtain ⟨c, hc, ca, cd⟩ := skip_two c3 a d
    obtain ⟨b, hb, ba, bc⟩ := skip_two a3 a c
    exact ⟨⟨a, b, c, d, ha, sub b hb, hc, hd, ba.symm, bc, cd, ad.symm⟩, ca.symm⟩
  · have gap : ∃ a, A a ∧ ¬ B a := by
      apply Classical.byContradiction
      intro no
      apply sub
      intro a ha
      apply Classical.byContradiction
      exact fun hb => no ⟨a, ha, hb⟩
    obtain ⟨a, ha, outside⟩ := gap
    obtain ⟨d, hd, da⟩ := skip_one d2 a
    obtain ⟨c, hc, ca, cd⟩ := skip_two c3 a d
    obtain ⟨b, hb, bc⟩ := skip_one b2 c
    exact ⟨⟨a, b, c, d, ha, hb, hc, hd, (fun e => outside (e.symm ▸ hb)), bc, cd, da⟩,
      ca.symm⟩

end W868.SquareListExtension

#print axioms W868.SquareListExtension.colour_square
#print axioms W868.SquareListExtension.colour_diamond
