/-! Failure of rational filtered lifting in rational coordinates for
the quadratic algebra with basis (1,t) and t² = 2. The extended source
level is the graph of multiplication by t. -/

namespace W863QuadraticLift

abbrev Coordinates := Rat × Rat

def ofRat (x : Rat) : Coordinates := (x, 0)

def timesRoot (z : Coordinates) : Coordinates := (2 * z.2, z.1)

theorem timesRoot_twice (z : Coordinates) :
    timesRoot (timesRoot z) = (2 * z.1, 2 * z.2) := rfl

/-- Multiplication in the quadratic algebra in the basis (1,t). -/
def mul (a z : Coordinates) : Coordinates :=
  (a.1 * z.1 + 2 * (a.2 * z.2), a.1 * z.2 + a.2 * z.1)

def add (u v : Coordinates) : Coordinates := (u.1 + v.1, u.2 + v.2)

theorem root_mul (z : Coordinates) : mul (0, 1) z = timesRoot z := by
  simp [mul, timesRoot, Rat.zero_add]

theorem timesRoot_add (u v : Coordinates) :
    timesRoot (add u v) = add (timesRoot u) (timesRoot v) := by
  apply Prod.ext
  · exact Rat.mul_add _ _ _
  · rfl

private theorem swap_mul (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc a b c, Rat.mul_comm a b, Rat.mul_assoc b a c]

theorem timesRoot_mul (a z : Coordinates) :
    timesRoot (mul a z) = mul a (timesRoot z) := by
  apply Prod.ext
  · change 2 * (a.1 * z.2 + a.2 * z.1) =
        a.1 * (2 * z.2) + 2 * (a.2 * z.1)
    rw [Rat.mul_add, swap_mul (2 : Rat) a.1 z.2]
  · change a.1 * z.1 + 2 * (a.2 * z.2) =
        a.1 * z.1 + a.2 * (2 * z.2)
    rw [swap_mul (2 : Rat) a.2 z.2]

def inGraph (p : Coordinates × Coordinates) : Prop :=
  p.2 = timesRoot p.1

theorem graph_add {p q : Coordinates × Coordinates} (hp : inGraph p) (hq : inGraph q) :
    inGraph (add p.1 q.1, add p.2 q.2) := by
  change add p.2 q.2 = timesRoot (add p.1 q.1)
  rw [timesRoot_add, show p.2 = timesRoot p.1 from hp, show q.2 = timesRoot q.1 from hq]

theorem graph_mul {p : Coordinates × Coordinates} (hp : inGraph p) (a : Coordinates) :
    inGraph (mul a p.1, mul a p.2) := by
  change mul a p.2 = timesRoot (mul a p.1)
  rw [timesRoot_mul, show p.2 = timesRoot p.1 from hp]

/-- The projection of the extended level is the entire target. -/
theorem strict_projection (z : Coordinates) :
    ∃ p : Coordinates × Coordinates, inGraph p ∧ p.1 = z :=
  ⟨(z, timesRoot z), rfl, rfl⟩

/-- The rational vectors of the extended level form the zero subspace. -/
theorem rational_points (x y : Rat) :
    inGraph (ofRat x, ofRat y) ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    change (y, (0 : Rat)) = ((2 : Rat) * 0, x) at h
    have hx : (0 : Rat) = x := congrArg Prod.snd h
    have hy : y = (2 : Rat) * 0 := congrArg Prod.fst h
    exact ⟨hx.symm, hy.trans (Rat.mul_zero _)⟩
  · rintro ⟨rfl, rfl⟩
    change ((0 : Rat), (0 : Rat)) = ((2 : Rat) * 0, 0)
    rw [Rat.mul_zero]

/-- In particular the rational target vector 1 has no rational filtered lift. -/
theorem one_has_no_lift :
    ¬ ∃ p : Rat × Rat, p.1 = 1 ∧ inGraph (ofRat p.1, ofRat p.2) := by
  rintro ⟨p, hp, h⟩
  have hz : p.1 = 0 := ((rational_points p.1 p.2).mp h).1
  exact (by decide : (1 : Rat) ≠ 0) (hp.symm.trans hz)

end W863QuadraticLift
