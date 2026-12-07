import Mathlib

namespace W868.AbelianRoot

open SimpleGraph

abbrev Group (V : Type*) := V →₀ ZMod 4

noncomputable def point {V : Type*} (a : V) : Group V := Finsupp.single a 1

noncomputable def root {V : Type*} (a b : V) : Group V := point a - point b

private theorem left_mem {V : Type*} (a b c d e f : V)
    (h : point a + point b + point c = point d + point e + point f) :
    a = d ∨ a = e ∨ a = f := by
  classical
  by_contra! hn
  have k := DFunLike.congr_fun h a
  simp only [Finsupp.add_apply, point, Finsupp.single_apply] at k
  simp [Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2] at k
  split_ifs at k <;> revert k <;> decide

private theorem pair_mem {V : Type*} (a b c d : V)
    (h : point a + point b = point c + point d) : a = c ∨ a = d := by
  classical
  by_contra! hn
  have k := DFunLike.congr_fun h a
  simp only [Finsupp.add_apply, point, Finsupp.single_apply] at k
  simp [Ne.symm hn.1, Ne.symm hn.2] at k
  split_ifs at k <;> revert k <;> decide

theorem point_injective {V : Type*} : Function.Injective (point (V := V)) := by
  classical
  intro x y eq
  by_contra ne
  have k := DFunLike.congr_fun eq x
  simp [point, Ne.symm ne] at k
  exact (by decide : (1 : ZMod 4) ≠ 0) k

theorem root_unique {V : Type*} {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (eq : root a b = root c d) : a = c ∧ b = d := by
  unfold root at eq
  have h : point a + point d = point c + point b := by rw [sub_eq_sub_iff_add_eq_add] at eq; simpa [add_comm] using eq
  rcases pair_mem _ _ _ _ h with rfl | bad
  · exact ⟨rfl, (point_injective (add_left_cancel h)).symm⟩
  · exact (hab bad).elim

/-- For exponent four, the difference of two nonzero roots is a nonzero root
only at a shared head or a shared tail. The surviving endpoints are determined. -/
theorem root_difference {V : Type*} {a b c d i j : V}
    (ab : a ≠ b) (cd : c ≠ d) (ij : i ≠ j)
    (h : root a b - root c d = root i j) :
    (a = c ∧ i = d ∧ j = b) ∨ (b = d ∧ i = a ∧ j = c) := by
  have bal : point a + point d + point j = point b + point c + point i := by
    unfold root at h
    linear_combination (norm := abel) h
  rcases left_mem _ _ _ _ _ _ bal with bad | ac | ai
  · exact (ab bad).elim
  · subst c
    have same : root i j = root d b := by unfold root at h ⊢; linear_combination (norm := abel) -h
    have db : d ≠ b := by
      rintro rfl
      have : point i = point j := sub_eq_zero.mp (by simpa [root] using same)
      exact ij (point_injective this)
    exact Or.inl ⟨rfl, root_unique ij db same⟩
  · subst i
    have p : point d + point j = point b + point c := by linear_combination (norm := abel) bal
    rcases pair_mem _ _ _ _ p with db | dc
    · subst d
      exact Or.inr ⟨rfl,rfl, point_injective (add_left_cancel p)⟩
    · exact (cd dc.symm).elim

end W868.AbelianRoot
#print axioms W868.AbelianRoot.root_difference
