import Init

/-! A long signed line cannot have a short projective hole when every
noncollinear triangle generates more than nine points. The grid calculations
take place in F₃². The ambient chart records only the additive and signed
translation laws used in the argument. -/
namespace NativeShortHole

abbrev Grid := Fin 3 × Fin 3
def plus (a b : Grid) : Grid := (a.1 + b.1, a.2 + b.2)
def neg (a : Grid) : Grid := (-a.1, -a.2)

structure Chart (P : Type) where
  point : Grid → P
  inj : ∀ a b, point a = point b → a = b
  add : P → P → P
  opp : P → P
  defect : P → P
  add_point : ∀ a b, add (point a) (point b) = point (plus a b)
  opp_point : ∀ a, opp (point a) = point (neg a)
  opp_defect : ∀ u, defect (opp u) = defect u
  side_defect : ∀ u, defect (add u (defect u)) = defect u

def third {P : Type} (c : Chart P) (x y : P) : P :=
  c.add (c.defect (c.add x (c.opp y))) (c.opp (c.add x y))

private theorem trits : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem diff_ne_zero (u v : Grid) (different : u ≠ v) :
    plus u (neg v) ≠ (0,0) := by
  have same : ∀ a b : Fin 3, a + -b = 0 → a = b := by decide
  intro h
  exact different (Prod.ext (same u.1 v.1 (congrArg Prod.fst h))
    (same u.2 v.2 (congrArg Prod.snd h)))

/-- The short hole and its proposed long orbit force every nonzero
difference of the nine-point grid to have its defect inside that grid. -/
theorem defects_in_grid {P : Type} (c : Chart P)
    (short : c.defect (c.point (0,1)) = c.point (0,0))
    (long : c.defect (c.point (1,0)) = c.point (0,1)) :
    ∀ u : Grid, u ≠ (0,0) → ∃ w : Grid, c.defect (c.point u) = c.point w := by
  have opposite (u w : Grid) (h : c.defect (c.point u) = c.point w) :
      c.defect (c.point (neg u)) = c.point w := by
    rw [← c.opp_point, c.opp_defect, h]
  have side (u w : Grid) (h : c.defect (c.point u) = c.point w) :
      c.defect (c.point (plus u w)) = c.point w := by
    calc
      c.defect (c.point (plus u w)) = c.defect (c.add (c.point u) (c.point w)) :=
        congrArg c.defect (c.add_point u w).symm
      _ = c.defect (c.point u) := by rw [← h, c.side_defect]
      _ = c.point w := h
  have v2 : c.defect (c.point (0,2)) = c.point (0,0) := opposite _ _ short
  have h11 : c.defect (c.point (1,1)) = c.point (0,1) := side _ _ long
  have h12 : c.defect (c.point (1,2)) = c.point (0,1) := side _ _ h11
  have h20 : c.defect (c.point (2,0)) = c.point (0,1) := opposite _ _ long
  have h21 : c.defect (c.point (2,1)) = c.point (0,1) := opposite _ _ h12
  have h22 : c.defect (c.point (2,2)) = c.point (0,1) := opposite _ _ h11
  rintro ⟨i,j⟩ hu
  rcases trits i with hi | hi | hi <;> rcases trits j with hj | hj | hj <;> subst i <;> subst j
  · exact False.elim (hu rfl)
  · exact ⟨_, short⟩
  · exact ⟨_, v2⟩
  · exact ⟨_, long⟩
  · exact ⟨_, h11⟩
  · exact ⟨_, h12⟩
  · exact ⟨_, h20⟩
  · exact ⟨_, h21⟩
  · exact ⟨_, h22⟩

theorem grid_closed {P : Type} (c : Chart P)
    (short : c.defect (c.point (0,1)) = c.point (0,0))
    (long : c.defect (c.point (1,0)) = c.point (0,1)) :
    ∀ u v : Grid, u ≠ v → ∃ w : Grid, third c (c.point u) (c.point v) = c.point w := by
  intro u v diff
  obtain ⟨w, hw⟩ := defects_in_grid c short long (plus u (neg v)) (diff_ne_zero u v diff)
  exact ⟨plus w (neg (plus u v)), by simp only [third, c.opp_point, c.add_point, hw]⟩

/-- A completion excluding closed nine-point subsystems cannot assign a
nonzero vertical defect to a signed orbit in an injective ternary chart. -/
theorem long_hole_nonshort {P : Type} (c : Chart P)
    (noClosedNine : ∀ f : Grid → P, (∀ u v, f u = f v → u = v) →
      (∀ u v, u ≠ v → ∃ w, third c (f u) (f v) = f w) → False)
    (short : c.defect (c.point (0,1)) = c.point (0,0)) :
    c.defect (c.point (1,0)) ≠ c.point (0,1) :=
  fun long => noClosedNine c.point c.inj (grid_closed c short long)

#print axioms defects_in_grid
#print axioms grid_closed
#print axioms long_hole_nonshort

end NativeShortHole
