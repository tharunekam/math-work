module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

open scoped BigOperators

namespace W101.ContactRigidity

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- Total incoming width minus total outgoing width at a horizontal segment. -/
def flux (bottom top : E → V) (width : E → ℤ) (v : V) : ℤ :=
  (∑ i, if top i = v then width i else 0) -
    ∑ i, if bottom i = v then width i else 0

private theorem node_eval (endpoint : E → V) (potential : V → ℤ) (width : E → ℤ) :
    (∑ v, potential v * ∑ i, if endpoint i = v then width i else 0) =
      ∑ i, potential (endpoint i) * width i := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

/-- Discrete summation by parts, with one edge for each tile. -/
theorem pairing (bottom top : E → V) (potential : V → ℤ) (width : E → ℤ) :
    (∑ i, (potential (top i) - potential (bottom i)) * width i) =
      ∑ v, potential v * flux bottom top width v := by
  simp_rw [flux, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [node_eval, node_eval]

/-- On a prescribed system of horizontal contacts, boundary heights and the sum
of the two side lengths of every tile determine all widths and heights. For an
oblong of short side k this prescribed sum is 2*k+1. -/
theorem dimensions_unique (bottom top : E → V) (outer : V → Prop)
    (level₁ level₂ : V → ℤ) (width₁ width₂ : E → ℤ)
    (fixed : ∀ v, outer v → level₁ v = level₂ v)
    (balanced : ∀ v, ¬ outer v → flux bottom top width₁ v = flux bottom top width₂ v)
    (perimeter : ∀ i, width₁ i + (level₁ (top i) - level₁ (bottom i)) =
        width₂ i + (level₂ (top i) - level₂ (bottom i))) :
    ∀ i, width₁ i = width₂ i ∧
      level₁ (top i) - level₁ (bottom i) = level₂ (top i) - level₂ (bottom i) := by
  classical
  let potential (v : V) := level₁ v - level₂ v
  have edge (i : E) :
      potential (top i) - potential (bottom i) = width₂ i - width₁ i := by
    have hi := perimeter i
    dsimp [potential]
    omega
  have hpair :
      (∑ i, (potential (top i) - potential (bottom i)) * width₁ i) =
        ∑ i, (potential (top i) - potential (bottom i)) * width₂ i := by
    rw [pairing, pairing]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : outer v
    · simp [potential, fixed v h]
    · rw [balanced v h]
  have zero : (∑ i, (width₁ i - width₂ i) * (width₁ i - width₂ i)) = 0 := by
    calc
      _ = ∑ i, ((potential (top i) - potential (bottom i)) * width₂ i -
               (potential (top i) - potential (bottom i)) * width₁ i) := by
             apply Finset.sum_congr rfl
             intro i _
             rw [edge]
             ring
      _ = 0 := by rw [Finset.sum_sub_distrib, hpair, sub_self]
  intro i
  have upper : (width₁ i - width₂ i) * (width₁ i - width₂ i) ≤ 0 := by
    rw [← zero]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (width₁ j - width₂ j))
      (Finset.mem_univ i)
  have prodzero := le_antisymm upper (mul_self_nonneg (width₁ i - width₂ i))
  have diff : width₁ i - width₂ i = 0 := (mul_eq_zero.mp prodzero).elim id id
  have eqw : width₁ i = width₂ i := sub_eq_zero.mp diff
  exact ⟨eqw, by have hp := perimeter i; omega⟩

end W101.ContactRigidity

#print axioms W101.ContactRigidity.pairing
#print axioms W101.ContactRigidity.dimensions_unique
