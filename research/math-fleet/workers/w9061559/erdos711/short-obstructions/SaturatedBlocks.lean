import Init

/-! The middle hits of a divisor through three adjacent length-n blocks. -/
namespace DistinctMultipleWindows

structure CrossingRow where
  left : Nat
  firstMiddle : Nat
  lastMiddle : Nat
  right : Nat

/-- When the first and last middle-hit lists have equal total mass, every
row points to the same first and last middle hit. -/
theorem all_stationary (rows : List CrossingRow)
    (ordered : ∀ r ∈ rows, r.firstMiddle ≤ r.lastMiddle)
    (balanced : (rows.map CrossingRow.firstMiddle).sum = (rows.map CrossingRow.lastMiddle).sum) :
    ∀ r ∈ rows, r.firstMiddle = r.lastMiddle := by
  have compare (xs : List CrossingRow) (h : ∀ r ∈ xs, r.firstMiddle ≤ r.lastMiddle) :
      (xs.map CrossingRow.firstMiddle).sum ≤ (xs.map CrossingRow.lastMiddle).sum := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x tl ih =>
      have hx := h x (by simp)
      have ht := ih (fun r hr => h r (by simp [hr]))
      simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add hx ht
  induction rows with
  | nil => simp
  | cons x tl ih =>
    have hx := ordered x (by simp)
    have ho : ∀ r ∈ tl, r.firstMiddle ≤ r.lastMiddle := fun r hr => ordered r (by simp [hr])
    have ht := compare tl ho
    simp only [List.map_cons, List.sum_cons] at balanced
    have hxEq : x.firstMiddle = x.lastMiddle := by omega
    have htEq : (tl.map CrossingRow.firstMiddle).sum = (tl.map CrossingRow.lastMiddle).sum := by omega
    intro r hr
    rcases List.mem_cons.mp hr with h | h
    · simpa only [h] using hxEq
    · exact ih ho htEq r h

private theorem tenTable : ∀ a b c : Fin 10,
    a.val+b.val+c.val ≤ 9 → 10 ≤ a.val*b.val → 10 ≤ c.val*b.val →
    a.val=2 ∧ b.val=5 ∧ c.val=2 := by decide

/-- The two product bounds uniquely determine the shape of a hypothetical
three-block obstruction with ten rows and fewer than ten neighbors. -/
theorem tenRowShape {x y z : Nat} (short : x+y+z ≤ 9)
    (left : 10 ≤ x*y) (right : 10 ≤ z*y) : x=2 ∧ y=5 ∧ z=2 :=
  tenTable ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ short left right

/-- Saturation at both boundaries makes the first and last middle-hit lists
permutations, since each middle point occurs twice. All rows then have an
arithmetic progression of three hits. One left point paired with three
increasing middle points would need three different right endpoints. -/
theorem noSaturatedTwoByFiveByTwo (rows : List CrossingRow)
    (ordered : ∀ r ∈ rows, r.firstMiddle ≤ r.lastMiddle)
    (sameGap : ∀ r ∈ rows, r.firstMiddle + r.lastMiddle = r.left + r.right)
    (balanced : (rows.map CrossingRow.firstMiddle).Perm (rows.map CrossingRow.lastMiddle))
    {x y₀ y₁ y₂ z₀ z₁ : Nat} (h01 : y₀ < y₁) (h12 : y₁ < y₂)
    (cover : ∀ y, y=y₀ ∨ y=y₁ ∨ y=y₂ → ∃ r ∈ rows, r.left=x ∧ r.firstMiddle=y)
    (ends : ∀ r ∈ rows, r.right=z₀ ∨ r.right=z₁) : False := by
  have fixed := all_stationary rows ordered balanced.sum_nat
  have midpoint (y : Nat) (selected : y=y₀ ∨ y=y₁ ∨ y=y₂) :
      2*y = x+z₀ ∨ 2*y=x+z₁ := by
    obtain ⟨r,hr,hx,hy⟩ := cover y selected
    have gap := sameGap r hr
    have heq := fixed r hr
    rcases ends r hr with h | h
    · left; omega
    · right; omega
  have p₀ := midpoint y₀ (Or.inl rfl)
  have p₁ := midpoint y₁ (Or.inr (Or.inl rfl))
  have p₂ := midpoint y₂ (Or.inr (Or.inr rfl))
  omega

#print axioms all_stationary
#print axioms tenRowShape
#print axioms noSaturatedTwoByFiveByTwo
end DistinctMultipleWindows
