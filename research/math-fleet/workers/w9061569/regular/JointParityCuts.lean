import Mathlib

namespace Erdos552

/-- Reciprocal target pairs are isolated from the other pairs and from
outside-target classes. Consequently the overlap relation has no induced P3. -/
theorem joint_parity_no_induced_path {I V : Type*} (f t : I → V)
    (hf : Function.Injective f) (R : I → I → Prop)
    (hnear : ∀ i j, i ≠ j → R i j →
      (t i = f j ∧ t j = f i) ∨ (t i = t j ∧ ∀ k, t i ≠ f k))
    (hshare : ∀ i j, i ≠ j → t i = t j → (∀ k, t i ≠ f k) → R i j)
    {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hrij : R i j) (hrjk : R j k) : R i k := by
  rcases hnear i j hij hrij with hp | ho
  · rcases hnear j k hjk hrjk with hp' | ho'
    · exact False.elim (hik (hf (hp.2.symm.trans hp'.1)))
    · exact False.elim (ho'.2 i hp.2)
  · rcases hnear j k hjk hrjk with hp' | ho'
    · exact False.elim (ho.2 k (ho.1.trans hp'.1))
    · exact hshare i k hik (ho.1.trans ho'.1) ho.2

/-- Symmetric block sums remain symmetric after subtracting a balanced
constant baseline. -/
theorem balanced_block_deviation_symm {I : Type*} (s a : I → ℤ)
    (M : I → I → ℤ)
    (hbase : ∀ i j, s i * a j = s j * a i)
    (hsym : ∀ i j, M i j + s i * a j = M j i + s j * a i)
    (i j : I) : M i j = M j i := by
  linarith only [hbase i j, hsym i j]

/-- Three roots sharing an outside endpoint have a positive signed triangle. -/
theorem joint_parity_signed_triangle (a b c : ℤ)
    (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) :
    (a*b)*(b*c)*(a*c) = 1 := by
  calc
    (a*b)*(b*c)*(a*c) = a^2*b^2*c^2 := by ring
    _ = 1 := by rw [ha, hb, hc]; norm_num

end Erdos552

#print axioms Erdos552.joint_parity_no_induced_path
#print axioms Erdos552.balanced_block_deviation_symm
#print axioms Erdos552.joint_parity_signed_triangle
