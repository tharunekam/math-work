import FormalConjectures.Other.Rule30

/-!
# The canonical one-step inverse at a 010 marker

The first three lemmas adapt the proofs of
`Rule30Equivalents.Preimages.eq_of_evol_one_eq_on`, `eq_true_of_window`,
and `eq_of_evol_one_eq_on_of_window` to `Rule30.step`.
Source: WolframInstitute/Rule30PrizeKit, commit
9cf48d591785a51168f591c763de379ae7bb22b6,
equivalents/Rule30Equivalents/Preimages.lean,
Git blob f6830215f6c846251187be41397a491a09fa4a90.
The final lemma packages one interval contraction with a marker at
distance at most S to the right of each site.
-/
namespace MathFleetW21Rule30

/-- Two known adjacent preimage cells let equal images propagate equality left. -/
theorem inverse_eq_of_step_eq_on {x y : ℤ → Bool} {p k : ℤ}
    (h : ∀ j, p < j → j ≤ k + 1 → Rule30.step x j = Rule30.step y j)
    (hk : x k = y k) (hk1 : x (k+1) = y (k+1)) :
    ∀ q, p ≤ q → q ≤ k + 1 → x q = y q := by
  have walk : ∀ n : ℕ, p ≤ k - n →
      x (k - n) = y (k - n) ∧ x (k - n + 1) = y (k - n + 1) := by
    intro n
    induction n with
    | zero => intro _; simpa using ⟨hk, hk1⟩
    | succ n ih =>
      intro hn
      have ih' := ih (by push_cast at hn; omega)
      have e := h (k - n) (by push_cast at hn; omega) (by omega)
      simp only [Rule30.step, ih'.1, ih'.2] at e
      refine ⟨?_, ?_⟩
      · have he : x (k - n - 1) = y (k - n - 1) := by
          generalize (y (k - n) || y (k - n + 1)) = c at e
          cases c <;> simpa using e
        rwa [show k - ((n + 1 : ℕ) : ℤ) = k - n - 1 by push_cast; ring]
      · rw [show k - ((n + 1 : ℕ) : ℤ) + 1 = k - n by push_cast; ring]
        exact ih'.1
  intro q hpq hq
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact hk1
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, q = k - n := ⟨(k - q).toNat, by omega⟩
    rw [hn]
    exact (walk n (by omega)).1

theorem inverse_black_of_marker {x : ℤ → Bool} {q : ℤ}
    (h0 : Rule30.step x q = false) (h1 : Rule30.step x (q+1) = true)
    (h2 : Rule30.step x (q+2) = false) : x (q-1) = true := by
  simp only [Rule30.step] at h0 h1 h2
  rw [show q + 1 - 1 = q by ring, show q + 1 + 1 = q + 2 by ring] at h1
  rw [show q + 2 - 1 = q + 1 by ring] at h2
  revert h0 h1 h2
  cases x (q-1) <;> cases x q <;> cases x (q+1) <;> cases x (q+2) <;>
    cases x (q+2+1) <;> decide

theorem inverse_eq_of_step_eq_on_of_marker {x y : ℤ → Bool} {p q : ℤ}
    (hpq : p < q)
    (h : ∀ j, p < j → j ≤ q+2 → Rule30.step x j = Rule30.step y j)
    (h0 : Rule30.step x q = false) (h1 : Rule30.step x (q+1) = true)
    (h2 : Rule30.step x (q+2) = false) : x p = y p := by
  have hx := inverse_black_of_marker h0 h1 h2
  have hy := inverse_black_of_marker (x := y) (q := q)
    (by rw [← h q hpq (by omega)]; exact h0)
    (by rw [← h (q+1) (by omega) (by omega)]; exact h1)
    (by rw [← h (q+2) (by omega) le_rfl]; exact h2)
  rcases eq_or_lt_of_le (show p ≤ q - 1 by omega) with hp | hp
  · rw [hp, hx, hy]
  have h2' : x (q-2) = y (q-2) := by
    have e := h (q-1) hp (by omega)
    simp only [Rule30.step] at e
    rw [show q - 1 - 1 = q - 2 by ring, hx, hy] at e
    simpa using e
  exact inverse_eq_of_step_eq_on (k := q-2)
    (fun j hj hj' => h j hj (by omega)) h2'
    (by rw [show q - 2 + 1 = q - 1 by ring, hx, hy]) p le_rfl (by omega)

theorem inverse_marker_interval (x y : ℤ → Bool) (a b S : ℤ)
    (hm : ∀ p : ℤ, ∃ q : ℤ, p < q ∧ q ≤ p+S ∧
      Rule30.step y q = false ∧ Rule30.step y (q+1) = true ∧
      Rule30.step y (q+2) = false)
    (ha : ∀ z : ℤ, a ≤ z → z ≤ b → Rule30.step x z = Rule30.step y z) :
    ∀ p : ℤ, a-1 ≤ p → p ≤ b-S-2 → x p = y p := by
  intro p hpa hpb
  obtain ⟨q, hpq, hq, h0, h1, h2⟩ := hm p
  exact (inverse_eq_of_step_eq_on_of_marker (x := y) (y := x) hpq
    (fun j hj hj' => (ha j (by omega) (by omega)).symm) h0 h1 h2).symm

end MathFleetW21Rule30
