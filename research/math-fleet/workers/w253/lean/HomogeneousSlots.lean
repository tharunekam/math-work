import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sum
import Aesop

namespace Erickson.Homogeneous

open Finset

/-- A class can give no new color, one shared color, or one color per token. -/
inductive Mode where
  | off | shared | unique
deriving DecidableEq

def Mode.count : Mode → Nat → Nat
  | .off, _ => 0
  | .shared, n => if 0 < n then 1 else 0
  | .unique, n => n

def Mode.paint {A : Type*} : Mode → A → Option (Option A)
  | .off, _ => none
  | .shared, _ => some none
  | .unique, a => some (some a)

def Mode.support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    Finset (Option A) :=
  match m with
  | .off => ∅
  | .shared => if s.Nonempty then {none} else ∅
  | .unique => s.image some

theorem Mode.mem_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) (q : Option A) :
    q ∈ m.support s ↔ ∃ x ∈ s, m.paint x = some q := by
  cases m with
  | off => simp [Mode.support, Mode.paint]
  | unique => simp [Mode.support, Mode.paint, Finset.mem_image]
  | shared =>
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw⟩ := hs
      simp only [Mode.support, Mode.paint, if_pos (show s.Nonempty from ⟨w, hw⟩), Finset.mem_singleton,
        Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨w, hw, rfl⟩
      · rintro ⟨_, _, h⟩
        exact h.symm
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.paint]

theorem Mode.card_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    (m.support s).card = m.count s.card := by
  cases m with
  | off => simp [Mode.support, Mode.count]
  | unique =>
    change (s.image some).card = s.card
    exact Finset.card_image_of_injective _ (fun _ _ e => Option.some.inj e)
  | shared =>
    by_cases hs : s.Nonempty
    · simp [Mode.support, Mode.count, hs, Finset.card_pos.mpr hs]
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.count]

theorem pair_tokens {A : Type*} [DecidableEq A] {S w : Finset A} :
    w ∈ S.powersetCard 2 ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ({i,j} : Finset A) = w := by
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨i,hs (by simp),j,hs (by simp),hij,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,rfl⟩
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj

structure Modes where
  leftEdges : Mode
  leftMarks : Mode
  rightEdges : Mode
  rightMarks : Mode
  cross : Mode

abbrev Raw (A B : Type*) :=
  (Finset A) ⊕ (A ⊕ ((Finset B) ⊕ (B ⊕ (A × B))))

abbrev Colored (A B : Type*) :=
  (Option (Finset A)) ⊕ ((Option A) ⊕ ((Option (Finset B)) ⊕ ((Option B) ⊕ Option (A × B))))

def rawPalette {A B : Type*} [DecidableEq A] [DecidableEq B] (S : Finset A) (T : Finset B) :
    Finset (Raw A B) :=
  (S.powersetCard 2).disjSum (S.disjSum ((T.powersetCard 2).disjSum (T.disjSum (S ×ˢ T))))

def palette {A B : Type*} [DecidableEq A] [DecidableEq B] (g : Modes) (S : Finset A) (T : Finset B) :
    Finset (Option (Colored A B)) :=
  ((g.leftEdges.support (S.powersetCard 2)).disjSum
    ((g.leftMarks.support S).disjSum ((g.rightEdges.support (T.powersetCard 2)).disjSum
      ((g.rightMarks.support T).disjSum (g.cross.support (S ×ˢ T)))))).insertNone

def Modes.mass (g : Modes) (a b : Nat) :=
  g.leftEdges.count (a.choose 2) + (g.leftMarks.count a +
    (g.rightEdges.count (b.choose 2) + (g.rightMarks.count b + g.cross.count (a*b)))) + 1

theorem palette_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) :
    (palette g S T).card = g.mass S.card T.card := by
  simp only [palette, Modes.mass, Finset.card_insertNone, Finset.card_disjSum,
    Mode.card_support, Finset.card_powersetCard, Finset.card_product]

end Erickson.Homogeneous
