import SubcubeTree

/-! Fill the final level from left to right. The two child vertex sets and
the root bit vary independently, giving an exact integer degree sum. -/
namespace MathFleet.W58.Subcube.Tree
open scoped BigOperators

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def assemble (b : Bool) (x : Finset I) (y : Finset J) : Finset (Branch I J) :=
  (if b then ({()} : Finset Unit) else ∅).disjSum (x.disjSum y)

@[simp] theorem root_assemble (b : Bool) (x : Finset I) (y : Finset J) :
    root I J ∈ assemble b x y ↔ b = true := by cases b <;> simp [root, assemble]

@[simp] theorem left_assemble (b : Bool) (x : Finset I) (y : Finset J) (i : I) :
    left I J i ∈ assemble b x y ↔ i ∈ x := by simp [left, assemble]

@[simp] theorem right_assemble (b : Bool) (x : Finset I) (y : Finset J) (j : J) :
    right I J j ∈ assemble b x y ↔ j ∈ y := by simp [right, assemble]

noncomputable def splitVertex (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Finset (Branch I J) ≃ Bool × Finset I × Finset J where
  toFun x := (decide (root I J ∈ x), restrict (left I J) x, restrict (right I J) x)
  invFun t := assemble t.1 t.2.1 t.2.2
  left_inv x := by
    ext k
    rcases k with u | (i | j)
    · cases u
      change root I J ∈ assemble _ _ _ ↔ root I J ∈ x
      simp
    · change left I J i ∈ assemble _ _ _ ↔ left I J i ∈ x
      simp
    · change right I J j ∈ assemble _ _ _ ↔ right I J j ∈ x
      simp
  right_inv := by
    rintro ⟨b,x,y⟩
    apply Prod.ext
    · change decide (root I J ∈ assemble b x y) = b
      cases b <;> simp
    · apply Prod.ext
      · change restrict (left I J) (assemble b x y) = x
        ext i
        simp
      · change restrict (right I J) (assemble b x y) = y
        ext j
        simp

noncomputable def mass (r : I → Row I) : ℕ := ∑ x : Finset I, (active r x).card

theorem order_vertices :
    Fintype.card (Finset (Branch I J)) =
      2 * Fintype.card (Finset I) * Fintype.card (Finset J) := by
  rw [Fintype.card_congr (splitVertex I J)]
  simp [Nat.mul_assoc]

theorem mass_rows (r : I → Row I) (s : J → Row J) :
    mass (rows r s) = 2 * Fintype.card (Finset I) * Fintype.card (Finset J)
      + Fintype.card (Finset J) * mass r + Fintype.card (Finset I) * mass s := by
  classical
  let val (t : Bool × Finset I × Finset J) :=
    1 + if t.1 then (active s t.2.2).card else (active r t.2.1).card
  have hv (x : Finset (Branch I J)) :
      (active (rows r s) x).card = val (splitVertex I J x) := by
    simpa [val, splitVertex] using (active_card r s x)
  unfold mass
  simp_rw [hv]
  rw [Equiv.sum_comp]
  simp [val, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, nsmul_eq_mul] <;> ring

structure Breadth (h k : ℕ) where
  I : Type
  [fintype : Fintype I]
  [decEq : DecidableEq I]
  row : I → Row I
  ownFree : ∀ i, (row i).FreeAt i
  square : SquareFree row
  order : Fintype.card I + 1 = 2^h + k
  degreeSum : 2^h * mass row = Fintype.card (Finset I) * (2^h * h + k)

attribute [instance] Breadth.fintype Breadth.decEq

noncomputable def joinBreadth {h a b : ℕ} (l : Breadth h a) (r : Breadth h b) :
    Breadth (h+1) (a+b) where
  I := Branch l.I r.I
  row := rows l.row r.row
  ownFree := free _ _ l.ownFree r.ownFree
  square := squareFree _ _ l.square r.square
  order := by
    have hl := l.order
    have hr := r.order
    simp only [Branch, Fintype.card_sum, Fintype.card_unit, pow_succ]
    omega
  degreeSum := by
    rw [mass_rows, order_vertices, pow_succ]
    have hl := congrArg (fun z : ℕ => 2 * Fintype.card (Finset r.I) * z) l.degreeSum
    have hr := congrArg (fun z : ℕ => 2 * Fintype.card (Finset l.I) * z) r.degreeSum
    dsimp only at hl hr
    nlinarith only [hl, hr]

noncomputable def firstLevel (b : Bool) : Breadth 0 (if b then 1 else 0) := by
  cases b
  · let w := perfect 0
    exact
      { I := w.I, row := w.row, ownFree := w.ownFree, square := w.square,
        order := by simpa using w.order,
        degreeSum := by simp [mass, w.degree] }
  · let w := perfect 1
    exact
      { I := w.I, row := w.row, ownFree := w.ownFree, square := w.square,
        order := by simpa using w.order,
        degreeSum := by simp [mass, w.degree] }

noncomputable def breadth (h k : ℕ) (hk : k ≤ 2^h) : Breadth h k := by
  induction h generalizing k with
  | zero =>
    have hk' : k ≤ 1 := by simpa using hk
    interval_cases k
    · exact firstLevel false
    · exact firstLevel true
  | succ h ih =>
    let a := min k (2^h)
    let b := k-a
    have ha : a ≤ 2^h := Nat.min_le_right _ _
    have ha' : a ≤ k := Nat.min_le_left _ _
    have hb : b ≤ 2^h := by
      dsimp [b, a]
      rw [pow_succ] at hk
      omega
    have hab : a+b=k := by dsimp [b]; omega
    exact hab ▸ joinBreadth (ih a ha) (ih b hb)

#print axioms mass_rows
#print axioms joinBreadth
#print axioms breadth
end MathFleet.W58.Subcube.Tree
