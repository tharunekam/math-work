import Mathlib

/-! Exact finite Chinese-remainder counts for divisibility cells. -/

namespace A071324.CRT

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A pair of coprime residue conditions is equivalent to the product of the cells. -/
def cellsEquiv {m n : ℕ} (h : m.Coprime n)
    (P : ZMod m → Prop) (Q : ZMod n → Prop) :
    {x : ZMod (m * n) // P ((ZMod.chineseRemainder h x).1) ∧
      Q ((ZMod.chineseRemainder h x).2)} ≃
    {x : ZMod m // P x} × {y : ZMod n // Q y} := by
  let e := ZMod.chineseRemainder h
  refine
    { toFun := fun x => (⟨(e x.val).1, x.property.1⟩,
        ⟨(e x.val).2, x.property.2⟩)
      invFun := fun x => ⟨e.symm (x.1.val, x.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change P (e (e.symm (x.1.val, x.2.val))).1 ∧
      Q (e (e.symm (x.1.val, x.2.val))).2
    simpa using And.intro x.1.property x.2.property
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.val
  · intro x
    apply Prod.ext <;> apply Subtype.ext <;> simp

theorem card_cells {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (P : ZMod m → Prop) (Q : ZMod n → Prop) :
    Fintype.card {x : ZMod (m * n) // P ((ZMod.chineseRemainder h x).1) ∧
      Q ((ZMod.chineseRemainder h x).2)} =
    Fintype.card {x : ZMod m // P x} * Fintype.card {y : ZMod n // Q y} := by
  classical
  exact (Fintype.card_congr (cellsEquiv h P Q)).trans (Fintype.card_prod _ _)

/-- The exact fraction of residues satisfying a cell predicate. -/
def cellDensity (m : ℕ) [NeZero m] (P : ZMod m → Prop) : ℝ := by
  classical
  exact (Fintype.card {x : ZMod m // P x} : ℝ) / (m : ℝ)

theorem cellDensity_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (P : ZMod m → Prop) (Q : ZMod n → Prop) :
    cellDensity (m * n) (fun x => P ((ZMod.chineseRemainder h x).1) ∧
      Q ((ZMod.chineseRemainder h x).2)) = cellDensity m P * cellDensity n Q := by
  classical
  -- Nat.card is independent of the Fintype chosen for the subtype predicate.
  have hcount :
      Nat.card {x : ZMod (m * n) // P ((ZMod.chineseRemainder h x).1) ∧
        Q ((ZMod.chineseRemainder h x).2)} =
      Nat.card {x : ZMod m // P x} * Nat.card {y : ZMod n // Q y} := by
    simpa only [Nat.card_prod] using Nat.card_congr (cellsEquiv h P Q)
  unfold cellDensity
  simp only [← Nat.card_eq_fintype_card, hcount, Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

theorem cells_natCast {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    ZMod.chineseRemainder h (k : ZMod (m * n)) =
      ((k : ZMod m), (k : ZMod n)) := by
  calc
    ZMod.chineseRemainder h (k : ZMod (m * n)) = (k : ZMod m × ZMod n) :=
      map_natCast (ZMod.chineseRemainder h) k
    _ = ((k : ZMod m), (k : ZMod n)) := by first | rfl | ext <;> simp

end

end A071324.CRT
