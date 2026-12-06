prelude
import Init.Data.Fin.Lemmas
import Init.Data.Fin.Fold
import Init.Data.Option.Lemmas
import Init.TacticsExtra

namespace W868.FoldCertificate

/-- A finite refutation of a three-colouring. A leaf tests an edge of the
conflict graph. An internal node exhausts the three colours of one label. -/
inductive Tree (n : Nat) where
  | clash (x y : Fin n)
  | split (x : Fin n) (zero one two : Tree n)

def mark {n : Nat} (s : Fin n → Option (Fin 3)) (x : Fin n) (a : Fin 3) (y : Fin n) :
    Option (Fin 3) := if y = x then some a else s y

def valid {n : Nat} (adj : Fin n → Fin n → Bool) (s : Fin n → Option (Fin 3)) :
    Tree n → Bool
  | .clash x y => adj x y && (s x).isSome && (s x == s y)
  | .split x l m r => valid adj (mark s x 0) l && valid adj (mark s x 1) m &&
      valid adj (mark s x 2) r

theorem sound {n : Nat} (adj : Fin n → Fin n → Bool) (t : Tree n)
    (s : Fin n → Option (Fin 3)) (ok : valid adj s t = true) (c : Fin n → Fin 3)
    (proper : ∀ x y, adj x y = true → c x ≠ c y)
    (consistent : ∀ x a, s x = some a → c x = a) : False := by
  induction t generalizing s with
  | clash x y =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨edge, present⟩, equal⟩ := ok
    cases h : s x with
    | none => simp [h] at present
    | some a =>
      exact proper x y edge ((consistent x a h).trans (consistent y a (equal ▸ h)).symm)
  | split x l m r il im ir =>
    simp only [valid, Bool.and_eq_true] at ok
    have keep : ∀ y a, mark s x (c x) y = some a → c y = a := by
      intro y a h
      by_cases eq : y = x
      · subst y
        simpa [mark] using h
      · exact consistent y a (by simpa [mark, eq] using h)
    have values : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases values (c x) with e | e | e
    · rw [e] at keep
      exact il _ ok.1.1 keep
    · rw [e] at keep
      exact im _ ok.1.2 keep
    · rw [e] at keep
      exact ir _ ok.2 keep

end W868.FoldCertificate

#print axioms W868.FoldCertificate.sound
