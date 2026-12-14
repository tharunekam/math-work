import E128Session46fb.D2Assemble

/-!
Session sess-20261214-0605-46fb. Independent literal type contracts for
semantic branch assembly. The second assertion spells out both signed append
systems, all row inequalities, homogeneous half mass and ordered graph energy.
It assumes both complete child cores and asserts no concrete D2 core.
-/

set_option autoImplicit false

namespace E128Expected46fb

open scoped BigOperators

theorem d2_assemble_system_ext_literal {m : ℕ}
    (row row' : Fin m → Fin 14 → ℤ) (beta beta' : Fin m → ℤ)
    (hrow : ∀ i j, row i j = row' i j)
    (hbeta : ∀ i, beta i = beta' i) :
    ({ row := row, beta := beta } : E128Session1a4f.Compact.LinearSystem m) =
      ({ row := row', beta := beta' } : E128Session1a4f.Compact.LinearSystem m) :=
  E128Session46fb.D2Assemble.system_ext _ _ hrow hbeta

theorem d2_assemble_split_literal {m : ℕ}
    (row : Fin m → Fin 14 → ℤ) (beta : Fin m → ℤ)
    (a : Fin 14 → ℤ) (b : ℤ) (g : E128Session1a4f.Compact.Graph)
    (hge : ∀ w : Fin 14 → ℝ,
      (∀ i, 0 ≤ w i) →
      (∀ k : Fin (m + 1), 0 ≤ ∑ i : Fin 14,
        (((40 * ((if h : k.val < m then row ⟨k.val, h⟩ else a) i) -
          (if h : k.val < m then beta ⟨k.val, h⟩ else b) : ℤ) : ℝ) * w i)) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i, t i) = (∑ i, w i) / 2 ∧
        (∑ i, ∑ j, (g.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25)
    (hle : ∀ w : Fin 14 → ℝ,
      (∀ i, 0 ≤ w i) →
      (∀ k : Fin (m + 1), 0 ≤ ∑ i : Fin 14,
        (((40 * ((if h : k.val < m then row ⟨k.val, h⟩ else fun j => -a j) i) -
          (if h : k.val < m then beta ⟨k.val, h⟩ else -b) : ℤ) : ℝ) * w i)) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i, t i) = (∑ i, w i) / 2 ∧
        (∑ i, ∑ j, (g.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25) :
    ∀ w : Fin 14 → ℝ,
      (∀ i, 0 ≤ w i) →
      (∀ k : Fin m, 0 ≤ ∑ i : Fin 14,
        (((40 * row k i - beta k : ℤ) : ℝ) * w i)) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i, t i) = (∑ i, w i) / 2 ∧
        (∑ i, ∑ j, (g.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25 :=
  E128Session46fb.D2Assemble.split_sound
    ({ row := row, beta := beta } : E128Session1a4f.Compact.LinearSystem m)
    a b g hge hle

end E128Expected46fb
