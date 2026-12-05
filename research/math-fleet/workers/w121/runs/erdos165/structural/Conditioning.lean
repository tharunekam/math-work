import Structural
import Mathlib.Tactic.FieldSimp

namespace Ramsey165.Structural

/-- The constant and linear terms of the closed-neighborhood gain cancel. -/
theorem regular_balance (d : ℕ) :
    1 - ((d:ℚ) + 2) * shearer (d+1) +
      ((d:ℚ)+1) * d * (shearer d - shearer (d+1)) = 0 := by
  rw [shearer.eq_2]
  field_simp
  ring

/-- For a (d+1)-regular triangle-free graph, c is the codegree from a
chosen vertex to each surviving vertex; hsum counts all its two-edge paths. -/
theorem centered_gain {V : Type*} (R : Finset V) (d : ℕ) (c : V → ℕ)
    (hsum : ∑ x ∈ R, (c x : ℚ) = ((d : ℚ)+1)*d) :
    1 - ((d:ℚ)+2)*shearer (d+1) +
      ∑ x ∈ R, (shearer (d+1 - c x) - shearer (d+1)) =
    ∑ x ∈ R, (shearer (d+1 - c x) - shearer (d+1) -
                 (c x : ℚ)*(shearer d - shearer (d+1))) := by
  conv_rhs => rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  linarith [regular_balance d]

/-- An identified pair exposes a deleted internal vertex of every original
three-edge path. The homomorphism only needs to preserve edges off D. -/
theorem deletion_hits_path {V W : Type*} {A : V → V → Prop} {B : W → W → Prop}
    {D : Set V} {f : V → W} (tri : TriangleFree B)
    (hom : ∀ ⦃u v⦄, u ∉ D → v ∉ D → A u v → B (f u) (f v))
    {u x y v : V} (hu : u ∉ D) (hv : v ∉ D) (same : f u = f v)
    (hx : A u x) (he : A x y) (hy : A y v) : x ∈ D ∨ y ∈ D := by
  by_contra h
  have nx : x ∉ D := fun e => h (Or.inl e)
  have ny : y ∉ D := fun e => h (Or.inr e)
  exact tri (hom hu nx hx) (hom nx ny he) (same.symm ▸ hom ny hv hy)

/-- Double-count the deleted internal vertices chosen for packed paths.
injectivity within a pair gives the row bound, and disjoint endpoints
across pairs give the column bound by the surviving boundary degree. -/
theorem packing_budget {I V : Type*} (pairs : Finset I) (D : Finset V)
    (packed : I → ℕ) (hit : I → V → ℕ) (boundary : V → ℕ)
    (row : ∀ i ∈ pairs, packed i ≤ ∑ x ∈ D, hit i x)
    (column : ∀ x ∈ D, (∑ i ∈ pairs, hit i x) ≤ boundary x) :
    (∑ i ∈ pairs, packed i) ≤ ∑ x ∈ D, boundary x := by
  calc
    _ ≤ ∑ i ∈ pairs, ∑ x ∈ D, hit i x := Finset.sum_le_sum row
    _ = ∑ x ∈ D, ∑ i ∈ pairs, hit i x := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum column

end Ramsey165.Structural

#print axioms Ramsey165.Structural.regular_balance
#print axioms Ramsey165.Structural.centered_gain
#print axioms Ramsey165.Structural.deletion_hits_path
#print axioms Ramsey165.Structural.packing_budget
