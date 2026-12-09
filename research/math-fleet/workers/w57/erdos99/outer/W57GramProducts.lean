import Mathlib

open scoped BigOperators

namespace W57.GramProducts

noncomputable def dot (p q : ℂ) : ℝ := p.re*q.re+p.im*q.im

/-- Coordinates of the displacement Σ aᵢuᵢ as real and imaginary finite sums. -/
noncomputable def eval {m : ℕ} (u : Fin m → ℂ) (a : Fin m → ℤ) : ℂ :=
  ⟨∑ i, (a i:ℝ)*(u i).re,∑ i, (a i:ℝ)*(u i).im⟩

/-- Independence of 1 and the indexed off-diagonal cosines over the rationals,
written with symmetric integer matrices. For unit directions the diagonal contributes
the matrix trace and each unordered off-diagonal entry contributes twice. -/
def Independent {m : ℕ} (u : Fin m → ℂ) : Prop :=
  ∀ M : Fin m → Fin m → ℤ, (∀ i j, M i j=M j i) →
    (∑ i, ∑ j, (M i j:ℝ)*dot (u i) (u j))=0 →
    (∑ i, M i i)=0 ∧ ∀ i j, i≠j → M i j=0

theorem normSq_eval {m : ℕ} (u : Fin m → ℂ) (a : Fin m → ℤ) :
    Complex.normSq (eval u a) = ∑ i, ∑ j, ((a i*a j:ℤ):ℝ)*dot (u i) (u j) := by
  rw [Complex.normSq_apply]
  simp only [eval,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [dot,Int.cast_mul]
  ring

private lemma difference {m : ℕ} (u : Fin m → ℂ) (a b : Fin m → ℤ) :
    Complex.normSq (eval u a)-Complex.normSq (eval u b) =
      ∑ i, ∑ j, ((a i*a j-b i*b j:ℤ):ℝ)*dot (u i) (u j) := by
  rw [normSq_eval,normSq_eval,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_sub,sub_mul]

theorem equal_invariants {m : ℕ} {u : Fin m → ℂ} (hI : Independent u)
    {a b : Fin m → ℤ} (h : Complex.normSq (eval u a)=Complex.normSq (eval u b)) :
    (∑ i, (a i)^2)=∑ i, (b i)^2 ∧ ∀ i j, i≠j → a i*a j=b i*b j := by
  let M (i j : Fin m) := a i*a j-b i*b j
  have hs (i j : Fin m) : M i j=M j i := by dsimp [M]; ring
  have hz : (∑ i, ∑ j, (M i j:ℝ)*dot (u i) (u j))=0 :=
    (difference u a b).symm.trans (sub_eq_zero.mpr h)
  obtain ⟨hdiag,hoff⟩ := hI M hs hz
  refine ⟨?_,fun i j hne => sub_eq_zero.mp (hoff i j hne)⟩
  apply sub_eq_zero.mp
  simpa only [M,Finset.sum_sub_distrib,pow_two] using hdiag

/-- Equal original lengths remain equal after arbitrary changes of all unit directions. -/
theorem equal_after_changing_directions {m : ℕ} {u : Fin m → ℂ} (hI : Independent u)
    {a b : Fin m → ℤ} (h : Complex.normSq (eval u a)=Complex.normSq (eval u b))
    (v : Fin m → ℂ) (hv : ∀ i, ‖v i‖=1) :
    Complex.normSq (eval v a)=Complex.normSq (eval v b) := by
  obtain ⟨hs,hp⟩ := equal_invariants hI h
  have ht (i : Fin m) : dot (v i) (v i)=1 := by
    change Complex.normSq (v i)=1
    rw [Complex.normSq_eq_norm_sq,hv,one_pow]
  have hrow (i : Fin m) :
      (∑ j, ((a i*a j-b i*b j:ℤ):ℝ)*dot (v i) (v j)) =
        ((a i^2-b i^2:ℤ):ℝ) := by
    rw [Finset.sum_eq_single i,ht,mul_one,pow_two,pow_two]
    · intro j _ hji
      rw [hp i j hji.symm,sub_self,Int.cast_zero,zero_mul]
    · simp
  apply sub_eq_zero.mp
  rw [difference]
  have hz : (∑ i, (a i^2-b i^2))=0 := by rw [Finset.sum_sub_distrib,hs,sub_self]
  calc
    _ = ∑ i, ((a i^2-b i^2 : ℤ) : ℝ) :=
      Finset.sum_congr rfl (fun i _ => hrow i)
    _ = ((∑ i, (a i^2-b i^2) : ℤ) : ℝ) := by simp only [Int.cast_sum]
    _ = 0 := by rw [hz,Int.cast_zero]

#print axioms equal_invariants
#print axioms equal_after_changing_directions

end W57.GramProducts
