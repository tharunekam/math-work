import Init

namespace W402.RankedAdvice

/-- Exchange two ordinary vertex labels in an already placed positive graph. -/
def transpose (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

theorem transpose_twice (a b x : Nat) : transpose a b (transpose a b x) = x := by
  by_cases ab : a = b
  · subst b
    by_cases xa : x = a
    · subst x
      simp [transpose]
    · simp [transpose, xa]
  · have ba : b ≠ a := Ne.symm ab
    by_cases xa : x = a
    · subst x
      simp [transpose, ba]
    · by_cases xb : x = b
      · subst x
        simp [transpose, ba]
      · simp [transpose, xa, xb]

theorem transpose_inside {a b n x : Nat} (ha : a < n) (hb : b < n) :
    transpose a b x < n ↔ x < n := by
  by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all [transpose]

theorem transpose_fixed {a b x : Nat} (xa : x ≠ a) (xb : x ≠ b) :
    transpose a b x = x := by
  simp [transpose, xa, xb]

/-- Equal positive-neighbor rows permit a simultaneous transposition at both
endpoints of an edge. The ambient graph need not have equal neighborhoods. -/
theorem transpose_edges {edge : Nat → Nat → Prop} {a b : Nat}
    (symmetric : ∀ i j, edge i j → edge j i)
    (rows : ∀ z, edge a z ↔ edge b z) (i j : Nat) :
    edge (transpose a b i) (transpose a b j) ↔ edge i j := by
  have left (x y : Nat) : edge (transpose a b x) y ↔ edge x y := by
    by_cases xa : x = a
    · subst x
      simpa [transpose] using (rows y).symm
    · by_cases xb : x = b
      · subst x
        simpa [transpose, xa] using rows y
      · rw [transpose_fixed xa xb]
  have flip (x y : Nat) : edge x y ↔ edge y x :=
    ⟨symmetric x y, symmetric y x⟩
  exact (left i (transpose a b j)).trans
    ((flip i (transpose a b j)).trans ((left j i).trans (flip j i)))

structure Placement (V : Type u) (adj : V → V → Prop) (edge : Nat → Nat → Prop)
    (order : Nat) where
  label : Nat → V
  distinct : ∀ i j, i < order → j < order → label i = label j → i = j
  edges : ∀ i j, i < order → j < order → edge i j → adj (label i) (label j)

/-- Reordering equal rows preserves an injective placement of the entire
partial graph into the same ambient graph. -/
def Placement.exchange {V : Type u} {adj : V → V → Prop} {edge : Nat → Nat → Prop}
    {order a b : Nat} (p : Placement V adj edge order) (ha : a < order)
    (hb : b < order) (symmetric : ∀ x y, edge x y → edge y x)
    (rows : ∀ z, edge a z ↔ edge b z) : Placement V adj edge order where
  label x := p.label (transpose a b x)
  distinct i j hi hj same := by
    have eq := p.distinct _ _ ((transpose_inside ha hb).2 hi)
      ((transpose_inside ha hb).2 hj) same
    have backwards := congrArg (transpose a b) eq
    simpa only [transpose_twice] using backwards
  edges i j hi hj present := p.edges _ _ ((transpose_inside ha hb).2 hi)
    ((transpose_inside ha hb).2 hj) ((transpose_edges symmetric rows i j).2 present)

/-- The new representative takes the old image of the chosen neighbor.
Both marked vertices and a pivot outside this class keep their images. -/
theorem Placement.exchange_representative {V : Type u} {adj : V → V → Prop}
    {edge : Nat → Nat → Prop} {order a b pivot : Nat} (p : Placement V adj edge order)
    (ha : a < order) (hb : b < order) (symmetric : ∀ x y, edge x y → edge y x)
    (rows : ∀ z, edge a z ↔ edge b z) (pa : pivot ≠ a) (pb : pivot ≠ b) :
    adj ((p.exchange ha hb symmetric rows).label pivot)
      ((p.exchange ha hb symmetric rows).label a) ↔ adj (p.label pivot) (p.label b) := by
  change adj (p.label (transpose a b pivot)) (p.label (transpose a b a)) ↔ _
  rw [transpose_fixed pa pb]
  simp [transpose]

#print axioms transpose_edges
#print axioms Placement.exchange
#print axioms Placement.exchange_representative

end W402.RankedAdvice
