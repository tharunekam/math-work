import RotationDivisibility

namespace Erdos132.RingUnitEquations

open OddPlaneTransport
open RotationDivisibility
open OMA.S_erdos_132 (rareDistances)

section Field

variable {K : Type*} [Field K]

def lensUnit (z : K) : K := 1 / z - 1

theorem difference_product {z w : K} (nz : z ≠ 0) (nw : w ≠ 0) (ne : z ≠ w) :
    (1 / w - 1 / z) * (1 / w + 1 / (z - w)) = (1 / w)^2 := by
  field_simp [nz,nw,sub_ne_zero.mpr ne] <;> ring

theorem divided_difference {R : Subring K} {z w : K}
    (nz : z ≠ 0) (nw : w ≠ 0) (ne : z ≠ w)
    (aw : 1 / w ∈ R) (pair : 1 / (z-w) ∈ R) :
    ∃ b ∈ R, (lensUnit w - lensUnit z) * b = (1 + lensUnit w)^2 := by
  refine ⟨1 / w + 1 / (z - w), R.add_mem aw pair, ?_⟩
  have h := difference_product nz nw ne
  calc
    _ = (1 / w - 1 / z) * (1 / w + 1 / (z-w)) := by unfold lensUnit; ring
    _ = (1/w)^2 := h
    _ = _ := by unfold lensUnit; ring

/-- In any overring that inverts 1/w, the difference of the two lens units is a unit. -/
theorem difference_inverse {R : Subring K} {z w : K}
    (nz : z ≠ 0) (nw : w ≠ 0) (ne : z ≠ w)
    (aw : 1 / w ∈ R) (wmem : w ∈ R) (pair : 1 / (z-w) ∈ R) :
    (lensUnit w - lensUnit z)⁻¹ ∈ R := by
  have product := difference_product nz nw ne
  have one : (lensUnit w - lensUnit z) * ((1/w + 1/(z-w)) * w^2) = 1 := by
    calc
      _ = ((1/w - 1/z) * (1/w + 1/(z-w))) * w^2 := by unfold lensUnit; ring
      _ = (1/w)^2 * w^2 := by rw [product]
      _ = 1 := by field_simp [nw]
  have nd : lensUnit w - lensUnit z ≠ 0 := by
    intro h
    rw [h,zero_mul] at one
    exact zero_ne_one one
  have eq : (lensUnit w - lensUnit z)⁻¹ = (1/w + 1/(z-w)) * w^2 := by
    calc
      _ = (lensUnit w - lensUnit z)⁻¹ * 1 := (mul_one _).symm
      _ = (lensUnit w - lensUnit z)⁻¹ *
          ((lensUnit w - lensUnit z) * ((1/w + 1/(z-w)) * w^2)) :=
        congrArg (fun y => (lensUnit w - lensUnit z)⁻¹ * y) one.symm
      _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ nd,one_mul]
  rw [eq]
  exact R.mul_mem (R.add_mem aw pair) (R.pow_mem wmem 2)

end Field

/-- The principal-divisibility conclusion on the original Euclidean distance predicate. -/
theorem actual_divides (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A) (cap : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
    (few : (rareDistances (model A)).card ≤ 1)
    {z w : ℂ} (za : z ∈ A) (wa : w ∈ A) (nz : z ≠ 0) (nw : w ≠ 0) (ne : z ≠ w) :
    ∃ b ∈ R, (lensUnit w - lensUnit z) * b = (1 + lensUnit w)^2 := by
  apply divided_difference nz nw ne
  · simpa only [sub_zero] using inverse_differences A R rot zero one cap few wa zero nw
  · exact inverse_differences A R rot zero one cap few za wa ne

/-- Distinct sites with the same reciprocal residue have zero reciprocal residue. -/
theorem residue_collision {ι k : Type*} [Field k] (a : ι → k)
    (certificate : ∀ i j, i ≠ j → ∃ b, (a i - a j) * b = (a i)^2)
    {i j : ι} (ne : i ≠ j) (eq : a i = a j) : a i = 0 := by
  obtain ⟨b,h⟩ := certificate i j ne
  rw [←eq,sub_self,zero_mul] at h
  simpa only [pow_two,mul_eq_zero,or_self] using h.symm

/-- At least |S|-(|k|-2) of the reciprocal residues of the non-anchor sites vanish. -/
theorem residue_count {ι k : Type*} [DecidableEq ι] [Field k] [Fintype k]
    (S : Finset ι) (a : ι → k) (avoid : ∀ i ∈ S, a i ≠ 1)
    (certificate : ∀ i j, i ≠ j → ∃ b, (a i - a j) * b = (a i)^2) :
    S.card + 2 ≤ (S.filter (fun i => a i = 0)).card + Fintype.card k := by
  classical
  let T := S.filter (fun i => a i ≠ 0)
  have hinj : Set.InjOn a T := by
    intro i hi j hj eq
    by_contra ne
    exact (Finset.mem_filter.mp hi).2 (residue_collision a certificate ne eq)
  have disjoint : Disjoint (T.image a) ({0,1} : Finset k) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have m := Finset.mem_filter.mp hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    exact hy.elim m.2 (avoid i m.1)
  have capacity := Finset.card_le_univ (T.image a ∪ ({0,1} : Finset k))
  rw [Finset.card_union_of_disjoint disjoint,Finset.card_image_of_injOn hinj] at capacity
  have two : ({0,1} : Finset k).card = 2 := by simp
  rw [two] at capacity
  have partition := Finset.card_filter_add_card_filter_not (s := S) (fun i => a i = 0)
  change (S.filter (fun i => a i = 0)).card + T.card = S.card at partition
  omega

#print axioms difference_product
#print axioms divided_difference
#print axioms difference_inverse
#print axioms actual_divides
#print axioms residue_collision
#print axioms residue_count

end Erdos132.RingUnitEquations
