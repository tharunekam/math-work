import Mathlib

namespace W868.TernaryRoot

abbrev Group (V : Type*) := V →₀ ZMod 3

noncomputable def point {V : Type*} (a : V) : Group V := Finsupp.single a 1

noncomputable def root {V : Type*} (a b : V) : Group V := point a - point b

private theorem pair_mem {V : Type*} (a b c d : V)
    (h : point a + point b = point c + point d) : a = c ∨ a = d := by
  classical
  by_contra! hn
  have k := DFunLike.congr_fun h a
  simp only [Finsupp.add_apply, point, Finsupp.single_apply] at k
  simp [Ne.symm hn.1, Ne.symm hn.2] at k
  split_ifs at k <;> revert k <;> decide

/-- At characteristic three, three equal coordinate vectors may cancel.
This is the only exceptional alternative to the matching-index argument. -/
private theorem triple_mem_or_constant {V : Type*} (a b c d e f : V)
    (h : point a + point b + point c = point d + point e + point f) :
    a = d ∨ a = e ∨ a = f ∨ (a = b ∧ a = c) := by
  classical
  by_cases hd : a = d
  · exact Or.inl hd
  by_cases he : a = e
  · exact Or.inr (Or.inl he)
  by_cases hf : a = f
  · exact Or.inr (Or.inr (Or.inl hf))
  have k := DFunLike.congr_fun h a
  simp only [Finsupp.add_apply, point, Finsupp.single_apply,
    if_pos rfl, if_neg (Ne.symm hd), if_neg (Ne.symm he), if_neg (Ne.symm hf)] at k
  by_cases hb : b = a <;> by_cases hc : c = a
  · exact Or.inr (Or.inr (Or.inr ⟨hb.symm,hc.symm⟩))
  · exfalso
    simp only [if_pos hb, if_neg hc] at k
    revert k
    decide
  · exfalso
    simp only [if_neg hb, if_pos hc] at k
    revert k
    decide
  · exfalso
    simp only [if_neg hb, if_neg hc] at k
    revert k
    decide

theorem point_injective {V : Type*} : Function.Injective (point (V := V)) := by
  classical
  intro x y eq
  by_contra ne
  have k := DFunLike.congr_fun eq x
  simp [point, Ne.symm ne] at k
  exact (by decide : (1 : ZMod 3) ≠ 0) k

theorem root_unique {V : Type*} {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (eq : root a b = root c d) : a = c ∧ b = d := by
  unfold root at eq
  have h : point a + point d = point c + point b := by
    rw [sub_eq_sub_iff_add_eq_add] at eq
    simpa [add_comm] using eq
  rcases pair_mem _ _ _ _ h with rfl | bad
  · exact ⟨rfl, (point_injective (add_left_cancel h)).symm⟩
  · exact (hab bad).elim

/-- The full ternary root-difference classification. The third case is
precisely the affine-line triangle absent at exponent four. -/
theorem root_difference {V : Type*} {a b c d i j : V}
    (ab : a ≠ b) (cd : c ≠ d) (ij : i ≠ j)
    (h : root a b - root c d = root i j) :
    (a = c ∧ i = d ∧ j = b) ∨ (b = d ∧ i = a ∧ j = c) ∨
      (a = d ∧ b = c ∧ i = b ∧ j = a) := by
  have bal : point a + point d + point j = point b + point c + point i := by
    unfold root at h
    linear_combination (norm := abel) h
  rcases triple_mem_or_constant _ _ _ _ _ _ bal with bad | ac | ai | ⟨ad,aj⟩
  · exact (ab bad).elim
  · subst c
    have same : root i j = root d b := by
      unfold root at h ⊢
      linear_combination (norm := abel) -h
    have db : d ≠ b := by
      rintro rfl
      have : point i = point j := sub_eq_zero.mp (by simpa [root] using same)
      exact ij (point_injective this)
    exact Or.inl ⟨rfl, root_unique ij db same⟩
  · subst i
    have p : point d + point j = point b + point c := by
      linear_combination (norm := abel) bal
    rcases pair_mem _ _ _ _ p with db | dc
    · subst d
      exact Or.inr (Or.inl ⟨rfl,rfl,point_injective (add_left_cancel p)⟩)
    · exact (cd dc.symm).elim
  · subst d
    subst j
    rcases triple_mem_or_constant _ _ _ _ _ _ bal.symm with ba | ba | ba | ⟨bc,bi⟩
    · exact (ab ba.symm).elim
    · exact (ab ba.symm).elim
    · exact (ab ba.symm).elim
    · exact Or.inr (Or.inr ⟨rfl,bc,bi.symm,rfl⟩)

theorem reverse_difference {V : Type*} (a b : V) :
    root a b - root b a = root b a := by
  classical
  ext x
  simp only [root, Finsupp.sub_apply, point, Finsupp.single_apply]
  split_ifs <;> decide

/-- In exponent two a translated triangle completes a parallelogram.
Adjacency is expressed abstractly so this applies to any Cayley graph. -/
theorem binary_parallelogram {A : Type*} [AddCommGroup A]
    (two : ∀ x : A, x+x=0) (adj : A → A → Prop)
    (shift : ∀ x y z, adj (x+z) (y+z) ↔ adj x y)
    {u v : A} (ou : adj 0 u) (ov : adj 0 v) (uv : adj u v) :
    adj 0 (u+v) ∧ adj u (u+v) ∧ adj v (u+v) := by
  constructor
  · simpa [two u,add_comm] using (shift u v u).2 uv
  constructor
  · simpa [add_comm] using (shift 0 v u).2 ov
  · simpa using (shift 0 u v).2 ou

end W868.TernaryRoot

#print axioms W868.TernaryRoot.root_unique
#print axioms W868.TernaryRoot.root_difference
#print axioms W868.TernaryRoot.reverse_difference
#print axioms W868.TernaryRoot.binary_parallelogram
