import FormalConjectures.Other.Rule30

/-!
# Local spacing implications for the actual left diagonals

Rowland's Proposition 2 gives the white-diagonal criterion for a period
doubling and the following black diagonal. These lemmas check the local
constraints supplied by a black diagonal at the next three and four
depths in the same canonical Rule 30 history.
-/

namespace MathFleetW21Rule30.LeftClock

def band (j : ℤ) (d t : ℕ) : Bool :=
  Rule30.state t (j + (d : ℤ) - (t : ℤ))

theorem band_step (j : ℤ) (d t : ℕ) :
    band j (d + 2) (t + 1) =
      xor (band j d t) (band j (d + 1) t || band j (d + 2) t) := by
  unfold band
  rw [Rule30.state_succ]
  unfold Rule30.step
  have hl : j + ((d + 2 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1 =
      j + (d : ℤ) - (t : ℤ) := by omega
  have hc : j + ((d + 2 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) =
      j + ((d + 1 : ℕ) : ℤ) - (t : ℤ) := by omega
  have hr : j + ((d + 2 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 =
      j + ((d + 2 : ℕ) : ℤ) - (t : ℤ) := by omega
  rw [hl, hr, hc]

private theorem equal_of_white_step (a b c next : Bool)
    (hs : next = xor a (b || c)) (hc : c = false) (hn : next = false) :
    a = b := by
  subst c
  subst next
  cases a <;> cases b <;> simp_all

theorem white_band_forces_equal (j : ℤ) (d N : ℕ)
    (hw : ∀ t : ℕ, N ≤ t → band j (d + 2) t = false) :
    ∀ t : ℕ, N ≤ t → band j d t = band j (d + 1) t := by
  intro t ht
  exact equal_of_white_step _ _ _ _ (band_step j d t) (hw t ht) (hw (t + 1) (by omega))

theorem black_white_distance_three_forces_period_two (j : ℤ) (N : ℕ)
    (hb : ∀ t : ℕ, N ≤ t → band j 0 t = true)
    (hw : ∀ t : ℕ, N ≤ t → band j 3 t = false) :
    ∀ t : ℕ, N ≤ t → band j 1 (t + 2) = band j 1 t := by
  have h12 := white_band_forces_equal j 1 N hw
  have flip (t : ℕ) (ht : N ≤ t) : band j 1 (t + 1) = !(band j 1 t) := by
    calc
      band j 1 (t + 1) = band j 2 (t + 1) := h12 _ (by omega)
      _ = xor (band j 0 t) (band j 1 t || band j 2 t) := band_step j 0 t
      _ = !(band j 1 t) := by
        rw [hb t ht, ← h12 t ht]
        cases band j 1 t <;> rfl
  intro t ht
  calc
    band j 1 (t + 2) = !(band j 1 (t + 1)) := flip (t + 1) (by omega)
    _ = !(!(band j 1 t)) := congrArg Bool.not (flip t ht)
    _ = band j 1 t := by cases band j 1 t <;> rfl

private theorem forced_black_pair (c z : Bool)
    (h : xor true (c || z) = xor c (z || z)) : c = true ∧ z = true := by
  cases c <;> cases z <;> simp_all

theorem black_excludes_white_distance_four (j : ℤ) (N : ℕ)
    (hb : ∀ t : ℕ, N ≤ t → band j 0 t = true) :
    ¬ (∀ t : ℕ, N ≤ t → band j 4 t = false) := by
  intro hw
  have h23 := white_band_forces_equal j 2 N hw
  have pair (t : ℕ) (ht : N ≤ t) : band j 1 t = true ∧ band j 2 t = true := by
    apply forced_black_pair
    calc
      xor true (band j 1 t || band j 2 t) = band j 2 (t + 1) := by
        rw [← hb t ht]
        exact (band_step j 0 t).symm
      _ = band j 3 (t + 1) := h23 _ (by omega)
      _ = xor (band j 1 t) (band j 2 t || band j 2 t) := by
        have step := band_step j 1 t
        change band j 3 (t + 1) = xor (band j 1 t) (band j 2 t || band j 3 t) at step
        rw [← h23 t ht] at step
        exact step
  have hnext := (pair (N + 1) (by omega)).2
  have hnow := pair N (by omega)
  have step := band_step j 0 N
  change band j 2 (N + 1) = xor (band j 0 N) (band j 1 N || band j 2 N) at step
  rw [hnext, hb N (by omega), hnow.1, hnow.2] at step
  cases step

end MathFleetW21Rule30.LeftClock

