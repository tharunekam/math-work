import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace A087597.PowerTenBlockResidues

/-- Append `length` copies of a decimal digit to a prefix. -/
def appendDigit (digit : ℕ) : ℕ → ℕ → ℕ
  | 0, prefix => prefix
  | length + 1, prefix => 10 * appendDigit digit length prefix + digit

/-- The unique decimal digit at distance five from a decimal digit. -/
def partner (b : ℕ) : ℕ := if b < 5 then b + 5 else b - 5

/-- The decimal blocks have digits b, partner b, b and lengths h, k, k. -/
def blocks (b h k : ℕ) : ℕ :=
  appendDigit b k (appendDigit (partner b) k (appendDigit b h 0))

private theorem prefix_congr {q x y : ℕ} (d k : ℕ) (h : x ≡ y [MOD q]) :
    appendDigit d k x ≡ appendDigit d k y [MOD q] := by
  induction k with
  | zero => exact h
  | succ k ih => exact ((Nat.ModEq.refl 10).mul ih).add (Nat.ModEq.refl d)

private theorem append_six (d n x : ℕ) :
    appendDigit d (n + 6) x = 1000000 * appendDigit d n x + 111111 * d := by
  simp only [appendDigit]
  omega

private theorem reduce_length {q : ℕ} (hp : 1000000 ≡ 1 [MOD q])
    (hr : 111111 ≡ 0 [MOD q]) (d x n : ℕ) :
    appendDigit d n x ≡ appendDigit d (n % 6) x [MOD q] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · rw [Nat.mod_eq_of_lt hn]
    · have e : n - 6 + 6 = n := by omega
      have he : appendDigit d n x =
          1000000 * appendDigit d (n - 6) x + 111111 * d := by
        simpa only [e] using append_six d (n - 6) x
      have step : appendDigit d n x ≡ appendDigit d (n - 6) x [MOD q] := by
        rw [he]
        simpa only [one_mul, zero_mul, Nat.add_zero] using
          (hp.mul (Nat.ModEq.refl (appendDigit d (n - 6) x))).add
            (hr.mul (Nat.ModEq.refl d))
      have smaller := ih (n - 6) (by omega)
      have same : (n - 6) % 6 = n % 6 := by omega
      rw [same] at smaller
      exact step.trans smaller

private theorem blocks_congr {q : ℕ} (hp : 1000000 ≡ 1 [MOD q])
    (hr : 111111 ≡ 0 [MOD q]) (b h k : ℕ) :
    blocks b h k ≡ blocks b (h % 6) (k % 6) [MOD q] := by
  have h₁ := reduce_length hp hr b 0 h
  have h₂ := (reduce_length hp hr (partner b) (appendDigit b h 0) k).trans
    (prefix_congr (partner b) (k % 6) h₁)
  exact (reduce_length hp hr b (appendDigit (partner b) k (appendDigit b h 0)) k).trans
    (prefix_congr b (k % 6) h₂)

private def hasSquare (q n : ℕ) : Prop := ∃ t : Fin q, (t.val * t.val) % q = n % q

private instance (q n : ℕ) : Decidable (hasSquare q n) :=
  inferInstanceAs (Decidable (∃ t : Fin q, (t.val * t.val) % q = n % q))

private theorem square_of_congr {q z x y : ℕ} (hq : 0 < q) (hz : z * z = 8 * x + 1)
    (h : x ≡ y [MOD q]) : hasSquare q (8 * y + 1) := by
  refine ⟨⟨z % q, Nat.mod_lt _ hq⟩, ?_⟩
  have ht : z % q ≡ z [MOD q] := by
    show z % q % q = z % q
    exact Nat.mod_mod _ _
  calc
    (z % q) * (z % q) ≡ z * z [MOD q] := ht.mul ht
    _ ≡ 8 * x + 1 [MOD q] := by rw [hz]
    _ ≡ 8 * y + 1 [MOD q] := ((Nat.ModEq.refl 8).mul h).add (Nat.ModEq.refl 1)

private theorem last_pair (b k x : ℕ) (hk : 2 ≤ k) :
    ∃ p, appendDigit b k x = 100 * p + 11 * b := by
  cases k with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨appendDigit b n x, ?_⟩
      simp only [appendDigit]
      omega

private theorem digit_table : ∀ b : Fin 10, 0 < b.val →
    hasSquare 25 (8 * (11 * b.val) + 1) → b.val = 1 ∨ b.val = 5 ∨ b.val = 6 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem length_table : ∀ b : Fin 10, ∀ h k : Fin 6,
    (b.val = 1 ∨ b.val = 5 ∨ b.val = 6) →
    hasSquare 11 (8 * blocks b.val h.val k.val + 1) →
    hasSquare 37 (8 * blocks b.val h.val k.val + 1) →
    hasSquare 7 (8 * blocks b.val h.val k.val + 1) →
    hasSquare 13 (8 * blocks b.val h.val k.val + 1) →
    k.val = 0 ∨ k.val = 2 ∨ k.val = 3 := by
  decide +kernel

/-- A square discriminant restricts both the repeated outside digit and the inner block length. -/
theorem necessary_residues (b h k z : ℕ) (hb : 0 < b) (hd : b < 10) (hk : 2 ≤ k)
    (hz : z * z = 8 * blocks b h k + 1) :
    (b = 1 ∨ b = 5 ∨ b = 6) ∧ (k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3) := by
  obtain ⟨p, he⟩ := last_pair b k (appendDigit (partner b) k (appendDigit b h 0)) hk
  have hb₂ : blocks b h k ≡ 11 * b [MOD 25] := by
    unfold blocks
    rw [he]
    simpa only [zero_mul, Nat.zero_add] using
      (((show 100 ≡ 0 [MOD 25] by decide).mul (Nat.ModEq.refl p)).add (Nat.ModEq.refl (11 * b)))
  have digit := digit_table ⟨b, hd⟩ hb (square_of_congr (by decide) hz hb₂)
  have test (q : ℕ) (hq : 0 < q) (hp : 1000000 ≡ 1 [MOD q]) (hr : 111111 ≡ 0 [MOD q]) :
      hasSquare q (8 * blocks b (h % 6) (k % 6) + 1) :=
    square_of_congr hq hz (blocks_congr hp hr b h k)
  refine ⟨digit, ?_⟩
  exact length_table ⟨b, hd⟩ ⟨h % 6, Nat.mod_lt _ (by decide)⟩
    ⟨k % 6, Nat.mod_lt _ (by decide)⟩ digit
    (test 11 (by decide) (by decide) (by decide)) (test 37 (by decide) (by decide) (by decide))
    (test 7 (by decide) (by decide) (by decide)) (test 13 (by decide) (by decide) (by decide))

end A087597.PowerTenBlockResidues
