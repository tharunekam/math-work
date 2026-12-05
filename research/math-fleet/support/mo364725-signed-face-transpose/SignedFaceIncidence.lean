import SignedComplement

/-! The coefficient of a simplex in the physical signed boundary matrix,
read in either direction. No choice of degree or subcomplex is necessary. -/
namespace W112.SignedFaceIncidence

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SignedComplement

variable {m : ℕ}

def delta (t : Face m) (s : Face m) : ℤ := if t=s then 1 else 0

/-- The coboundary of the delta function at s, evaluated on insert v s,
is exactly the registered simplex orientation sign. -/
theorem coboundary_delta_insert (s : Face m) {v : Fin m} (fresh : v∉s) :
    cobd (delta s) (insert v s) = sgn (insert v s) v := by
  classical
  unfold cobd
  rw [Finset.sum_eq_single v]
  · rw [Finset.erase_insert fresh]
    simp [delta]
  · intro w _ ne
    have stays : v∈(insert v s).erase w :=
      Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_insert_self _ _⟩
    have eq : s≠(insert v s).erase w := fun h => fresh (by rw [h];exact stays)
    simp [delta,eq]
  · intro h
    exact False.elim (h (Finset.mem_insert_self _ _))

/-- For any two physical simplices, the boundary coefficient is the
transposed coboundary coefficient, including both zero cases. -/
theorem boundary_delta_transpose (s t : Face m) : bd (delta t) s = cobd (delta s) t := by
  classical
  by_cases isFace : ∃ v : Fin m, v∉s ∧ insert v s=t
  · obtain ⟨v,fresh,rfl⟩ := isFace
    exact (bd_unit_insert s fresh).trans (coboundary_delta_insert s fresh).symm
  · have left : bd (delta t) s = 0 := by
      unfold bd
      apply Finset.sum_eq_zero
      intro v hv
      have ne : t≠insert v s := fun h => isFace ⟨v,(Finset.mem_sdiff.mp hv).2,h.symm⟩
      simp [delta,ne]
    have right : cobd (delta s) t = 0 := by
      unfold cobd
      apply Finset.sum_eq_zero
      intro v hv
      have ne : s≠t.erase v := by
        intro h
        apply isFace
        refine ⟨v,?_,?_⟩
        · rw [h]
          exact Finset.notMem_erase _ _
        · rw [h,Finset.insert_erase hv]
      simp [delta,ne]
    exact left.trans right.symm

end W112.SignedFaceIncidence
