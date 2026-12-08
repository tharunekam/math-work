import Physical

namespace PentominoPhysical

theorem row_bounds {n : ℕ} {q : Slot n} {p : ℕ × ℕ}
    (hp : p ∈ footprint q) : q.1.val ≤ p.1 ∧ p.1 ≤ q.1.val + 2 := by
  rcases p with ⟨r,c⟩
  have ha := q.2.2.1.isLt
  simp only [footprint, OMA.S_oeis_a214294.vCells, Finset.mem_union,
    Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hp
  rcases hp with ⟨k,hk,hr,hc⟩ | ⟨k,hk,hr,hc⟩ <;> dsimp <;> omega

/-- A tile assigned to the left and a tile assigned to the right
can intersect only within the two gap rows. Transposition gives the
column version used by the edge frontier sweep. -/
theorem overlap_in_two_rows {n cut : ℕ} {q r : Slot n}
    (left : q.1.val < cut) (right : cut ≤ r.1.val)
    {p : ℕ × ℕ} (hql : p ∈ footprint q) (hqr : p ∈ footprint r) :
    p.1 = cut ∨ p.1 = cut + 1 := by
  have hq := row_bounds hql
  have hr := row_bounds hqr
  omega

/-- Endpoint occupancy in the two gap rows controls every possible
collision between opposite tile families, including the buffer cells. -/
theorem gap_disjoint {n cut : ℕ} (L R : Finset (Slot n))
    (left : ∀ q ∈ L, q.1.val < cut) (right : ∀ r ∈ R, cut ≤ r.1.val) :
    Disjoint (L.biUnion footprint) (R.biUnion footprint) ↔
      ∀ p : ℕ × ℕ, p.1 = cut ∨ p.1 = cut + 1 →
        p ∈ L.biUnion footprint → p ∉ R.biUnion footprint := by
  constructor
  · intro h p _ hp
    exact Finset.disjoint_left.mp h hp
  · intro h
    apply Finset.disjoint_left.mpr
    intro p hp hpr
    obtain ⟨q,hq,hqp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r,hr,hrp⟩ := Finset.mem_biUnion.mp hpr
    exact h p (overlap_in_two_rows (left q hq) (right r hr) hqp hrp) hp hpr

end PentominoPhysical

#print axioms PentominoPhysical.overlap_in_two_rows
#print axioms PentominoPhysical.gap_disjoint
