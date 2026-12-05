import FinitePhysicalSelection

/-! An entry-by-entry matrix presentation of the registered chamber map. -/
namespace W112.PhysicalIncidenceMatrix

open OMA.S_mo_364725 W112.DualShape
open W112.FinitePhysicalSelection

variable {m : ℕ}

def matrix (a : Fin m) (Y : Family m) (p : ℕ) : Matrix (Ridge a p) (Chamber Y p) ℤ :=
  fun r t => bd (fun s => if s=t.val then 1 else 0) r.val

private theorem expand (Y : Family m) (p : ℕ) (z : Chamber Y p → ℤ) (s : Face m) :
    extend Y p z s = ∑ t : Chamber Y p, z t * (if s=t.val then 1 else 0) := by
  classical
  by_cases h : s ∈ Y ∧ s.card = p+2
  · let u : Chamber Y p := ⟨s,h⟩
    rw [Finset.sum_eq_single u]
    · simp [extend,h,u]
    · intro t _ htu
      have diff : s ≠ t.val := fun he => htu (Subtype.ext he.symm)
      simp [diff]
    · simp
  · have absent (t : Chamber Y p) : s ≠ t.val := fun he => h (he ▸ t.property)
    simp [extend,h,absent]

/-- Evaluate the full signed simplex boundary at an arbitrary face, including
faces that contain the vertex used for a projected row basis. -/
theorem full_boundary_eval (Y : Family m) (p : ℕ) (z : Chamber Y p → ℤ) (r : Face m) :
    (∑ t : Chamber Y p,bd (fun s => if s=t.val then 1 else 0) r * z t) =
      bd (extend Y p z) r := by
  classical
  change (∑ t : Chamber Y p, (∑ v ∈ Finset.univ \ r,
    sgn (insert v r) v * (if insert v r=t.val then 1 else 0)) * z t) =
    ∑ v ∈ Finset.univ \ r, sgn (insert v r) v * extend Y p z (insert v r)
  simp_rw [expand Y p z,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The projected matrix uses the original physical incidence at each nonapex ridge. -/
theorem matrix_mulVec (a : Fin m) (Y : Family m) (p : ℕ) (z : Chamber Y p → ℤ) :
    (matrix a Y p).mulVec z = physical a Y p z := by
  funext r
  exact full_boundary_eval Y p z r.val

theorem actual_incidence (a : Fin m) (Y : Family m) (p : ℕ)
    (r : Ridge a p) (t : Chamber Y p) (v : Fin m)
    (off : v ∉ r.val) (ht : insert v r.val=t.val) :
    matrix a Y p r t = sgn t.val v := by
  classical
  unfold matrix bd
  rw [Finset.sum_eq_single v]
  · simp [ht]
  · intro x hx xv
    have absent : x ∉ r.val := (Finset.mem_sdiff.mp hx).2
    have diff : insert x r.val ≠ t.val := by
      intro eq
      have present : x ∈ insert v r.val := by
        rw [ht,←eq]
        exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp present).elim xv absent
    simp [diff]
  · intro h
    exact False.elim (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,off⟩))

theorem missing_incidence (a : Fin m) (Y : Family m) (p : ℕ)
    (r : Ridge a p) (t : Chamber Y p) (outside : ¬r.val ⊆ t.val) :
    matrix a Y p r t = 0 := by
  classical
  unfold matrix bd
  apply Finset.sum_eq_zero
  intro v _
  have diff : insert v r.val ≠ t.val := by
    intro h
    exact outside (h ▸ Finset.subset_insert v r.val)
  simp [diff]

theorem ambient_matrix_surjective {n p : ℕ} {X : Family m} (dim : m = n+(p+1)+2)
    (a : Fin m) (cx : IsComplex X) (dx : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X)
    (ax : Acyclic X) :
    Function.Surjective (matrix a (W112.DualPhysicalSurjectivity.fullDual X) p).mulVec := by
  intro f
  obtain ⟨z,h⟩ := ambient_surjective dim a cx dx vx ax f
  exact ⟨z,(matrix_mulVec _ _ _ _).trans h⟩

end W112.PhysicalIncidenceMatrix
