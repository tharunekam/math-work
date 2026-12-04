import FormalConjectures.Other.Rule30

/-!
# Finite temporal profiles and a left edge

Tigran Nersissian proved unbounded diagonal periods. The Wolfram
Rule 30 Prize Kit's `Rule30LeftUnbounded` uses distinct adjacent temporal
profiles to bound a common period. Here the finite-state argument uses
only a left edge and a fixed rule recovering the preceding symbol. Applied
to temporal words, this is the adjacent-profile obstruction underlying
the existing unbounded-diagonal-period result.
-/

namespace MathFleetW21Rule30

/-- A two-symbol backward recurrence over a finite alphabet rules out a
bi-infinite profile with a constant left half and a different edge. -/
theorem no_finite_left_edge_profile {α : Type*} [Finite α]
    (z : α) (w : ℤ → α) (G : α → α → α)
    (west : ∀ j : ℤ, j < 0 → w j = z) (edge : w 0 ≠ z)
    (prev : ∀ j : ℤ, w (j - 2) = G (w (j - 1)) (w j)) : False := by
  let pair (j : ℤ) : α × α := (w (j - 1), w j)
  let pred (a : α × α) : α × α := (G a.1 a.2, a.1)
  have step (j : ℤ) : pair (j - 1) = pred (pair j) := by
    change (w (j - 1 - 1), w (j - 1)) = (G (w (j - 1)) (w j), w (j - 1))
    rw [show j - 1 - 1 = j - 2 by omega, prev j]
  have rewind (d : ℕ) (i j : ℤ) (h : pair i = pair j) :
      pair (i - (d : ℤ)) = pair (j - (d : ℤ)) := by
    induction d with
    | zero => simpa using h
    | succ d ih =>
      rw [show i - ((d + 1 : ℕ) : ℤ) = (i - (d : ℤ)) - 1 by omega,
          show j - ((d + 1 : ℕ) : ℤ) = (j - (d : ℤ)) - 1 by omega,
          step (i - (d : ℤ)), step (j - (d : ℤ)), ih]
  have distinct (i j : ℕ) (hij : i < j) : pair (i : ℤ) ≠ pair (j : ℤ) := by
    intro h
    have hb := congrArg Prod.snd (rewind j i j h)
    change w ((i : ℤ) - (j : ℤ)) = w ((j : ℤ) - (j : ℤ)) at hb
    rw [sub_self, west ((i : ℤ) - (j : ℤ)) (by omega)] at hb
    exact edge hb.symm
  have inj : Function.Injective (fun n : ℕ => pair (n : ℤ)) := by
    intro i j h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (distinct i j hlt h).elim
    · exact heq
    · exact (distinct j i hgt h.symm).elim
  letI : Finite ℕ := Finite.of_injective (fun n : ℕ => pair (n : ℤ)) inj
  exact not_finite ℕ

end MathFleetW21Rule30
