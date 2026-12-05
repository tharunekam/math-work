import BinaryLift
import Mathlib.FieldTheory.Finite.GaloisField

/-! Recover all integer orders from full and partial affine columns. -/

namespace W68BinaryOrder

open W68BinaryInsertions

theorem rectangle_of_interval {k q n : ℕ} (hroom : k + 2 ≤ q)
    (hlo : k * q ≤ n) (hhi : n ≤ q ^ 2) :
    ∃ t r, k ≤ t ∧ t < q ∧ r ≤ q ∧ n = t * q + r := by
  have hq : 0 < q := by omega
  rw [pow_two] at hhi
  by_cases top : n = q * q
  · refine ⟨q - 1, q, by omega, by omega, le_rfl, ?_⟩
    calc n = q * q := top
      _ = (q - 1 + 1) * q := by rw [show q - 1 + 1 = q by omega]
      _ = (q - 1) * q + q := by ring
  · have hu : n < q * q := by omega
    refine ⟨n / q, n % q, (Nat.le_div_iff_mul_le hq).mpr hlo,
      (Nat.div_lt_iff_lt_mul hq).mpr hu, (Nat.mod_lt n hq).le, ?_⟩
    calc n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
      _ = n / q * q + n % q := by ac_rfl

theorem interval_of_rectangles {k q n : ℕ} (hroom : k + 2 ≤ q)
    (hlo : k * q ≤ n) (hhi : n ≤ q ^ 2)
    (tiles : ∀ t r, k ≤ t → t < q → r ≤ q → Realized (t * q + r) k) :
    Realized n k := by
  obtain ⟨t, r, ht, htq, hr, rfl⟩ := rectangle_of_interval hroom hlo hhi
  exact tiles t r ht htq hr

/-- An arbitrary number of distinct labels up to the size of the field. -/
noncomputable def labels {F : Type*} [Fintype F] {r : ℕ} (hr : r ≤ Fintype.card F) :
    Fin r ↪ F := by
  let emb : Fin r ↪ Fin (Fintype.card F) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hr⟩, fun _ _ h => Fin.ext (congrArg Fin.val h)⟩
  exact emb.trans (Fintype.equivFin F).symm.toEmbedding

/-- Specialize the field-uniform rectangle theorem to each power of two.
The conclusion has exactly the input shape of the square-band quantifier bridge. -/
theorem binary_interval_of_tiles
    (tiles : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
      (k t r : ℕ), 2 ≤ k → k % 2 = 0 → k + 2 ≤ Fintype.card F →
      k ≤ t → t < Fintype.card F → r ≤ Fintype.card F →
      Realized (t * Fintype.card F + r) k)
    (m k n : ℕ) (hk : 2 ≤ k) (hroom : k + 2 ≤ 2 ^ m) (heven : k % 2 = 0)
    (hlo : k * 2 ^ m ≤ n) (hhi : n ≤ (2 ^ m) ^ 2) : Realized n k := by
  classical
  have hm : m ≠ 0 := by
    intro hz
    subst m
    simp only [pow_zero] at hroom
    omega
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 m
  letI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm
  apply interval_of_rectangles hroom hlo hhi
  intro t r ht htq hr
  rw [← hcard] at hroom htq hr ⊢
  exact tiles F k t r hk heven hroom ht htq hr

#print axioms W68BinaryOrder.rectangle_of_interval
#print axioms W68BinaryOrder.interval_of_rectangles
#print axioms W68BinaryOrder.labels
#print axioms W68BinaryOrder.binary_interval_of_tiles

end W68BinaryOrder
