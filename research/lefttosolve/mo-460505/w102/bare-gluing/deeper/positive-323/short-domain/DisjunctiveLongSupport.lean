import FixedVectorHostSupport

namespace W102.BoundaryProjection
open W102.SignedHostProjection

structure SignedFamily where
  key : Nat
  direction : Nat
  total : Nat
  support : List Nat
  deriving DecidableEq

structure Row where
  id : Nat
  cells : List (Nat × Nat)
  deriving DecidableEq

def blocked (c : SignedFamily) (r : Row) : Bool :=
  (c.support.any fun p => decide (p ∈ r.cells.map Prod.fst)) &&
    !decide ((c.direction, c.total) ∈ r.cells)

/-- An actual realization selects one of the signed rows. A different support
point may certify that the candidate would have to use each selected host. -/
theorem excluded_of_disjunctive_supports {Host : Type}
    (G : Geometry Nat Host Nat) (c : SignedFamily) (rows : List Row)
    (hc : G.long c.key)
    (support : ∀ p, p ∈ c.support → G.onSupport p c.key)
    (realized : ∃ r ∈ rows, ∃ h : Host,
      (∀ p, p ∈ r.cells.map Prod.fst → G.inHost p h) ∧
      (G.carries h c.key → (c.direction, c.total) ∈ r.cells))
    (checked : rows.all (blocked c) = true) : ¬ G.occurs c.key := by
  obtain ⟨r, hr, h, haxis, hentry⟩ := realized
  have both : (∃ p, p ∈ c.support ∧ p ∈ r.cells.map Prod.fst) ∧
      (c.direction, c.total) ∉ r.cells := by
    simpa [blocked, List.any_eq_true] using List.all_eq_true.mp checked r hr
  obtain ⟨⟨p, hp, seen⟩, missing⟩ := both
  exact excluded_of_fixed_host_missing_long G hc (support p hp) (haxis p seen)
    (fun carries => missing (hentry carries))

/-- Read any concrete coordinate forced by every option of a certified row cover. -/
theorem total_mem_of_table_cover (values : List Nat) (d : Nat) (D : Nat → Nat)
    (rows : List Row) (realized : ∃ r ∈ rows, ∀ p t, (p,t) ∈ r.cells → D p = t)
    (checked : rows.all (fun r => values.any (fun t => decide ((d,t) ∈ r.cells))) = true) :
    D d ∈ values := by
  obtain ⟨r, hr, agrees⟩ := realized
  obtain ⟨t, ht, hcell⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked r hr)
  have h := agrees d t (of_decide_eq_true hcell)
  exact h.symm ▸ ht

end W102.BoundaryProjection
#print axioms W102.BoundaryProjection.excluded_of_disjunctive_supports
#print axioms W102.BoundaryProjection.total_mem_of_table_cover
