import W34GroupTest

/-! # First moments of signed labels in a fiber of a graph -/

open scoped BigOperators

namespace W34GraphMoments

variable {B C : Type*}

noncomputable def labels [Fintype B] [DecidableEq B] [DecidableEq C] (f : B → C) : Finset (B × C) :=
  Finset.univ.image (fun b => (b,f b))

def weight [DecidableEq B] [Zero C] (r : B) (p : B × C) : C := if p.1=r then p.2 else 0

theorem sum_labels [Fintype B] [DecidableEq B] [DecidableEq C] {D : Type*} [AddCommMonoid D]
    (f : B → C) (w : B × C → D) :
    (∑ a ∈ labels f, w a) = ∑ i : B, w (i,f i) := by
  classical
  apply Finset.sum_image
  intro i hi j hj h
  exact congrArg Prod.fst h

variable [AddCommGroup B] [Fintype B] [DecidableEq B] [AddCommGroup C]

omit [Fintype B] [DecidableEq B] in
theorem sub_iff_swap (x y r : B) : x-y=r ↔ y=x-r := by
  constructor
  · intro h
    rw [← h]
    abel
  · intro h
    rw [h]
    abel

omit [DecidableEq B] in
theorem sum_shift (f : B → C) (d : B) : (∑ y : B, f (y+d)) = ∑ y : B, f y := by
  let e : B ≃ B := ⟨(fun y => y+d),(fun y => y-d),by intro y; simp,by intro y; simp⟩
  exact e.sum_comp f

theorem triple_moment (f : B → C) (r : B) :
    (∑ i : B, ∑ j : B, ∑ k : B,
      if i+j-k=r then f i+f j-f k else 0) =
      (Fintype.card B) • (∑ i : B, f i) := by
  classical
  have hs (i : B) : (∑ j : B, f (i+j-r)) = ∑ j : B, f j := by
    calc
      _ = ∑ j : B, f (j+(i-r)) := by
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        abel
      _ = _ := sum_shift f (i-r)
  calc
    _ = ∑ i : B, ∑ j : B, (f i+f j-f (i+j-r)) := by simp [sub_iff_swap]
    _ = ∑ i : B, (Fintype.card B) • f i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, add_sub_cancel_right,
        Finset.sum_const, Finset.card_univ]
    _ = _ := by rw [Finset.smul_sum]

theorem doubled_moment (f : B → C) (r : B) :
    (∑ i : B, ∑ j : B, if i+i-j=r then f i+f i-f j else 0) =
      (2:ℤ) • (∑ i : B, f i) - ∑ i : B, f (i+i-r) := by
  classical
  simp [sub_iff_swap,Finset.sum_sub_distrib,Finset.sum_add_distrib,two_zsmul]

omit [AddCommGroup B] in
theorem sum_weight [Fintype C] (r : B) : (∑ p : B × C, weight r p) = ∑ y : C, y := by
  classical
  calc
    _ = ∑ i : B, ∑ y : C, if i=r then y else 0 := Fintype.sum_prod_type _
    _ = ∑ i : B, if i=r then ∑ y : C, y else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i=r <;> simp [h]
    _ = _ := by simp

theorem twice_group_sum_zero [Fintype C] : (2:ℤ) • (∑ y : C, y) = 0 := by
  classical
  let e : C ≃ C := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  have he : (∑ y : C, -y) = ∑ y : C, y := e.sum_comp id
  rw [Finset.sum_neg_distrib] at he
  rw [two_zsmul]
  calc
    _ = -(∑ y : C, y)+(∑ y : C, y) := congrArg (fun x => x+(∑ y : C,y)) he.symm
    _ = 0 := neg_add_cancel _

end W34GraphMoments
