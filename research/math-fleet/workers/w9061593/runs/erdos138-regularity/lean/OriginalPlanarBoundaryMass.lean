import TrimOriginalRebasedHorizontalBoundary

open Finset

namespace E138Regularity.PhysicalProbeSampling

/-- On a comparable second prime, the genuine pair exceptions and both
horizontal boundary strips together leave at least half of the target
original density. The retained sites have density at least δ/48 after
embedding in the prime-by-height rectangle. -/
theorem original_planar_boundary_mass {W H P C : ℕ} {δ : ℝ} (dp : 0<δ) (cp : 0<C)
    (host : P≤24*W) (cost : 192≤δ*(C:ℝ)) (S E : Finset (Fin W × Fin H))
    (mass : δ*((W*H:ℕ):ℝ)≤S.card) (exceptions : (E.card:ℝ)≤δ*((W*H:ℕ):ℝ)/4) :
    ∃ A : Finset (Fin W × Fin H), A ⊆ S \ E ∧
      (∀ w ∈ A, P/C≤w.1.val ∧ w.1.val+P/C<W) ∧
      (δ/2)*((W*H:ℕ):ℝ)≤A.card ∧ (δ/48)*((P*H:ℕ):ℝ)≤A.card := by
  classical
  obtain ⟨A,sub,inside,left⟩ := trim_original_rebased_horizontal_boundary S E (P/C)
  let R := P/C
  have cpos : 0<(C:ℝ) := by exact_mod_cast cp
  have rUpper : (R:ℝ)*C≤(P:ℝ) := by exact_mod_cast Nat.div_mul_le_self P C
  have hst : (P:ℝ)≤24*(W:ℝ) := by exact_mod_cast host
  have scale := mul_le_mul_of_nonneg_right cost (by positivity : 0≤(W:ℝ)/8)
  have horizon : (R:ℝ)≤δ*(W:ℝ)/8 := by
    by_contra! bad
    have strict := mul_lt_mul_of_pos_right bad cpos
    nlinarith only [strict,scale,rUpper,hst]
  have strip := mul_le_mul_of_nonneg_right horizon (by positivity : 0≤(H:ℝ))
  have missing : (S.card:ℝ)≤(A.card:ℝ)+(E.card:ℝ)+2*(R:ℝ)*H := by exact_mod_cast left
  have half : (δ/2)*((W*H:ℕ):ℝ)≤A.card := by
    push_cast at mass exceptions ⊢
    nlinarith only [mass,exceptions,strip,missing]
  refine ⟨A,sub,inside,half,?_⟩
  apply le_trans _ half
  push_cast
  have pad := mul_le_mul_of_nonneg_right hst (by positivity : 0≤δ*(H:ℝ))
  nlinarith only [pad]

end E138Regularity.PhysicalProbeSampling
