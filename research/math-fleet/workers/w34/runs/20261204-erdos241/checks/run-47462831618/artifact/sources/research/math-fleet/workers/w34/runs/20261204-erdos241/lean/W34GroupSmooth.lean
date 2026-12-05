import W34GroupSigned

/-! # Translation sums on a finite abelian group -/

open scoped BigOperators

namespace W34GroupSmooth

open W34GroupSigned

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def forward (A : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ a ∈ A, f (x+a)

noncomputable def backward (A : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ a ∈ A, f (x-a)

def shiftEquiv (s : G) : G ≃ G where
  toFun x := x+s
  invFun x := x-s
  left_inv x := by simp
  right_inv x := by simp

theorem sum_translate (f : G → ℝ) (s : G) :
    ∑ x : G, f (x+s) = ∑ x : G, f x := (shiftEquiv s).sum_comp f

theorem sum_forward (A : Finset G) (f : G → ℝ) :
    ∑ x : G, forward A f x = (A.card:ℝ)*∑ x : G, f x := by
  classical
  unfold forward
  rw [Finset.sum_comm]
  simp only [sum_translate, Finset.sum_const, nsmul_eq_mul]

theorem adjoint (A : Finset G) (f g : G → ℝ) :
    ∑ x : G, backward A f x * g x = ∑ x : G, f x * forward A g x := by
  classical
  simp only [backward, forward, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a ∈ A, ∑ x : G, f (x-a)*g x := Finset.sum_comm
    _ = ∑ a ∈ A, ∑ x : G, f x*g (x+a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Fintype.sum_equiv (shiftEquiv (-a)) _ _ (fun x => by
        simp [shiftEquiv, sub_eq_add_neg])
    _ = _ := Finset.sum_comm

omit [Fintype G] in
theorem commute (A : Finset G) (w : G → ℝ) :
    forward A (backward A w) = backward A (forward A w) := by
  classical
  funext x
  simp only [forward,backward]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  abel

omit [Fintype G] in
theorem forward_nonneg (A : Finset G) {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) (x : G) :
    0 ≤ forward A w x := Finset.sum_nonneg (fun a _ => hw (x+a))

end W34GroupSmooth
