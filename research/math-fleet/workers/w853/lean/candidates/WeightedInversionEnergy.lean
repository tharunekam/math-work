import OMAStatements.S_oeis_a085807

/-!
Subtracting twice the sum of inversion value differences from squared
positional energy gives a permutation invariant. On the ascending
distance word both quantities vanish at initial position one.
-/

namespace MathFleet.W853

private theorem mapped_sum (f : ℤ → ℤ) {l l' : List ℤ} (h : l.Perm l') :
    (l.map f).sum = (l'.map f).sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap a b l => simp only [List.map_cons, List.sum_cons, add_left_comm]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem weighted_inversion_energy :
  ∀ (E : ℤ → List ℤ → ℤ) (I : List ℤ → ℤ),
    (∀ i, E i [] = 0) →
    (∀ i a l, E i (a :: l) = (a - i)^2 + E (i + 1) l) →
    I [] = 0 →
    (∀ a l, I (a :: l) = (l.map (fun b => max (a - b) 0)).sum + I l) →
    ∀ (l l' : List ℤ), l.Perm l' → ∀ i, E i l - 2 * I l = E i l' - 2 * I l' := by
  intro E I _hE0 hE _hI0 hI l l' h
  induction h with
  | nil => intro i; rfl
  | cons a h ih =>
    intro i
    have hs := mapped_sum (fun b : ℤ => max (a - b) 0) h
    have ht := ih (i + 1)
    rw [hE, hE, hI, hI, hs]
    linarith
  | swap a b l =>
    intro i
    by_cases hab : a ≤ b
    · have hp : 0 ≤ b - a := by omega
      have hn : a - b ≤ 0 := by omega
      simp only [hE, hI, List.map_cons, List.sum_cons, max_eq_left hp, max_eq_right hn]
      ring
    · have hp : 0 ≤ a - b := by omega
      have hn : b - a ≤ 0 := by omega
      simp only [hE, hI, List.map_cons, List.sum_cons, max_eq_left hp, max_eq_right hn]
      ring
  | trans h₁ h₂ ih₁ ih₂ => exact fun i => (ih₁ i).trans (ih₂ i)

end MathFleet.W853
