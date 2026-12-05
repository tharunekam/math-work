import ComplementaryCofaces

/-! A sequence of original higher simplices can pivot the omitted faces.
Earlier pivots may occur in later simplices. The physical orientation signs
are the same as in the registered chain differential. -/
namespace W112.OrderedCofaces

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.DualShape
open W112.FinitePhysicalSelection W112.PhysicalIncidenceMatrix
open W112.PhysicalColumnRelations W112.OmittedChamberCriterion
open W112.ComplementaryCofaces
open W112.DualPhysicalSurjectivity (fullDual)

theorem unit_of_ordered_signs {I : Type*} [Fintype I] [DecidableEq I]
    {s : ℕ} (M : Matrix I I ℤ) (order : Fin s ≃ I)
    (below : ∀ i j : Fin s, j < i → M (order i) (order j) = 0)
    (signs : ∀ i : I, M i i * M i i = 1) : IsUnit M.det := by
  let D := M.submatrix order order
  have upper : D.IsUpperTriangular := by
    intro i j h
    exact below i j h
  have eq : M.det = ∏ i : Fin s, M (order i) (order i) :=
    (Matrix.det_submatrix_equiv_self order M).symm.trans (Matrix.det_of_isUpperTriangular upper)
  have sq : M.det * M.det = 1 := by
    rw [eq, ← Finset.prod_mul_distrib]
    simp only [signs, Finset.prod_const_one]
  exact ⟨⟨M.det, M.det, sq, sq⟩, rfl⟩

theorem ordered_coface_unit {m p s : ℕ} (a : Fin m) (Y : Family m)
    (k : Ridge a p ↪ Chamber Y p) (l : Omitted k ↪ Chamber Y (p+1))
    (order : Fin s ≃ Omitted k)
    (add : Omitted k → Fin m) (fresh : ∀ i, add i ∉ i.val.val)
    (face : ∀ i, insert (add i) i.val.val = (l i).val)
    (earlier : ∀ i j : Fin s, j < i → ¬(order i).val.val ⊆ (l (order j)).val) :
    IsUnit (((nextMatrix Y p).submatrix (fun i : Omitted k => i.val) l).det) := by
  classical
  apply unit_of_ordered_signs _ order
  · intro i j lt
    let t := order i
    let r : Ridge (add t) (p+1) := ⟨t.val.val, t.val.property.2, fresh t⟩
    exact missing_incidence (add t) Y (p+1) r (l (order j)) (earlier i j lt)
  · intro i
    let r : Ridge (add i) (p+1) := ⟨i.val.val, i.val.property.2, fresh i⟩
    have v : nextMatrix Y p i.val (l i) = sgn (l i).val (add i) :=
      actual_incidence (add i) Y (p+1) r (l i) (add i) (fresh i) (face i)
    change nextMatrix Y p i.val (l i) * nextMatrix Y p i.val (l i) = 1
    rw [v]
    exact sgn_square _ _

theorem extension_of_ordered_cofaces {m n p s : ℕ} {X : Family m}
    (dim : m = n+(p+1)+2) (hn : 0 < n) (a : Fin m)
    (cx : IsComplex X) (dx : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X)
    (k : Ridge a p ↪ Chamber (fullDual X) p)
    (l : Omitted k ↪ Chamber (fullDual X) (p+1)) (order : Fin s ≃ Omitted k)
    (add : Omitted k → Fin m) (fresh : ∀ i, add i ∉ i.val.val)
    (face : ∀ i, insert (add i) i.val.val = (l i).val)
    (earlier : ∀ i j : Fin s, j < i → ¬(order i).val.val ⊆ (l (order j)).val) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ t : Face m, t.card = n → t ∈ Y :=
  extension_of_complementary_unit dim hn a cx dx vx ax k l
    (ordered_coface_unit a (fullDual X) k l order add fresh face earlier)

end W112.OrderedCofaces
