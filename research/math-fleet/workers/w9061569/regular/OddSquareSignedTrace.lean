import Mathlib

namespace Erdos552

/-- Negative subspace of the common-label principal block: the group-zero
    subspace and the singleton-zero-sum subspace together suffice. -/
theorem odd_signed_negative_count (k z t u n : ℕ)
    (hk : k = z+t+u) (hz : 2*z+t ≤ k)
    (hn : u+(t-1) ≤ n) : k ≤ 2*n+1 := by
  omega

/-- Two old-coordinate norm contributions can be combined without a support-size loss. -/
theorem odd_signed_old_norm (a b u v x y : ℝ)
    (hx : x ≤ a*u) (hy : y ≤ b*v)
    (hxy : 0 ≤ x+y) :
    (x+y)^2 ≤ (a^2+b^2)*(u^2+v^2) := by
  have h1 : 0 ≤ a*u+b*v-(x+y) := by linarith
  have h2 : 0 ≤ a*u+b*v+(x+y) := by linarith
  have h3 := mul_nonneg h1 h2
  nlinarith only [h3, sq_nonneg (a*v-b*u)]

/-- The new-row Frobenius budget retains the negative inertia index. -/
theorem odd_signed_new_budget (D q w s : ℝ)
    (hD : 5 ≤ D) (hq : 2 ≤ q) (hw : 2 ≤ w)
    (hs : s ≤ 4*w*D) :
    (8*q+2)*s+2*(D+1) ≤ 37*q*w*D := by
  have h0 : 0 ≤ D := by linarith
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*q+2 by linarith)
  have h2 : 8*w*D ≤ 4*q*w*D := by
    have h := mul_nonneg (show 0 ≤ 4*q-8 by linarith)
      (show 0 ≤ w*D by positivity)
    nlinarith only [h]
  have h3 : 4 ≤ q*w := by
    have h := mul_nonneg (show 0 ≤ q-2 by linarith)
      (show 0 ≤ w-2 by linarith)
    nlinarith only [h,hq,hw]
  have h4 : 4*D ≤ q*w*D := mul_le_mul_of_nonneg_right h3 h0
  have h5 : 2*(D+1) ≤ 4*D := by linarith
  nlinarith only [h1,h2,h4,h5]

/-- The sign-sensitive product has a symmetric expression. -/
theorem odd_signed_inertia_product (p q w r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hwp : w ≤ p) (hwq : w ≤ q) (hr : r = p+q)
    (he : w=p ∨ w=q) :
    p*q*w = w^2*(r-w) ∧ p*q*w ≤ r^3/8 := by
  have h0 : 0 ≤ r := by linarith
  have h1 : 4*p*q ≤ r^2 := by rw [hr]; nlinarith only [sq_nonneg (p-q)]
  have h2 : 2*w ≤ r := by linarith
  have h3 := mul_le_mul_of_nonneg_right h1 hw
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
  constructor
  · rcases he with h|h <;> rw [h,hr] <;> ring
  · nlinarith only [h3,h4]

/-- Cancel the positive order parameter in the trace budget. -/
theorem odd_signed_trace_exclusion (D K a b : ℝ)
    (hD : 0 < D) (ht : D+1 ≤ a+b)
    (hs : (a+b)^2 ≤ K*D) : D < K := by
  have h1 : D^2 < (D+1)^2 := by nlinarith
  have h2 : (D+1)^2 ≤ (a+b)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ a+b+D+1 by linarith)]
  have h3 : D^2 < K*D := lt_of_lt_of_le h1 (le_trans h2 hs)
  by_contra! hh
  have hm := mul_le_mul_of_nonneg_right hh (le_of_lt hD)
  nlinarith only [h3,hm]

/-- Improved cubic constant and unbalanced-inertia tradeoff. -/
theorem odd_signed_rank_growth (D p q w r a b : ℝ)
    (hD : 5 ≤ D) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hw : 0 ≤ w) (hwp : w ≤ p) (hwq : w ≤ q)
    (hr : r=p+q) (he : w=p ∨ w=q)
    (ha : a^2 ≤ 5*r^2*D) (hb : b^2 ≤ 37*p*q*w*D)
    (ht : D+1 ≤ a+b) :
    D < 11*r^3 ∧ D < 10*r^2+74*w^2*(r-w) := by
  have h0 : 0 ≤ D := by linarith
  have hr4 : 4 ≤ r := by linarith
  have hprod := odd_signed_inertia_product p q w r
    (by linarith) (by linarith) hw hwp hwq hr he
  have h1 : a^2 ≤ (5/4)*r^3*D := by
    have hm := mul_nonneg (show 0 ≤ r-4 by linarith)
      (show 0 ≤ r^2*D by positivity)
    nlinarith only [ha,hm]
  have h2 : b^2 ≤ (37/8)*r^3*D := by
    have hm := mul_le_mul_of_nonneg_right hprod.2 h0
    nlinarith only [hb,hm]
  have h3 : (a+b)^2 ≤ 11*r^3*D := by
    have hpos : 0 ≤ r^3*D := by positivity
    nlinarith only [h1,h2,hpos,sq_nonneg (2*a-b)]
  have h4 : (a+b)^2 ≤ (10*r^2+74*w^2*(r-w))*D := by
    have hp' : 37*p*q*w*D = 37*w^2*(r-w)*D := by
      calc
        37*p*q*w*D = 37*(p*q*w)*D := by ring
        _ = 37*(w^2*(r-w))*D := by rw [hprod.1]
        _ = 37*w^2*(r-w)*D := by ring
    rw [hp'] at hb
    nlinarith only [ha,hb,sq_nonneg (a-b)]
  exact ⟨odd_signed_trace_exclusion D (11*r^3) a b (by linarith) ht h3,
    odd_signed_trace_exclusion D (10*r^2+74*w^2*(r-w)) a b
      (by linarith) ht h4⟩

/-- The centered kernel of the rectangular block is invariant, and the
    old diagonal block squares to D there.  The hypotheses are the
    exact cross, row-sum and Gram block identities. -/
theorem odd_block_centered_kernel
    {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]
    (A : U →ₗ[ℚ] U) (C : V →ₗ[ℚ] V)
    (F : V →ₗ[ℚ] U) (G : U →ₗ[ℚ] V)
    (su : U →ₗ[ℚ] ℚ) (sv : V →ₗ[ℚ] ℚ)
    (oneU : U) (oneV : V) (D : ℚ)
    (cross : ∀ u, G (A u)+C (G u) = (su u) • oneV)
    (rows : ∀ u, su (A u)+sv (G u) = (D+1)*su u)
    (gram : ∀ u, A (A u)+F (G u) = D • u+(su u) • oneU)
    (u : U) (hu : G u=0) (hs : su u=0) :
    G (A u)=0 ∧ su (A u)=0 ∧ A (A u)=D • u := by
  have h1 := cross u
  have h2 := rows u
  have h3 := gram u
  simp [hu,hs] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

/-- The defective block has the same invariance on its centered
    rectangular kernel intersected with the defect kernel. -/
theorem odd_block_centered_defect
    {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]
    (A : U →ₗ[ℚ] U) (C : V →ₗ[ℚ] V)
    (F : V →ₗ[ℚ] U) (G : U →ₗ[ℚ] V) (E : V →ₗ[ℚ] V)
    (su : U →ₗ[ℚ] ℚ) (sv : V →ₗ[ℚ] ℚ)
    (oneU : U) (oneV : V) (D : ℚ)
    (cross : ∀ v, A (F v)+F (C v) = (sv v) • oneU)
    (rows : ∀ v, su (F v)+sv (C v) = (D+1)*sv v)
    (gram : ∀ v, G (F v)+C (C v) = D • v+(sv v) • oneV+E v)
    (comm : ∀ v, E (C v)=C (E v))
    (v : V) (hv : F v=0) (hs : sv v=0) (he : E v=0) :
    F (C v)=0 ∧ sv (C v)=0 ∧ E (C v)=0 ∧ C (C v)=D • v := by
  have h1 := cross v
  have h2 := rows v
  have h3 := gram v
  have h4 := comm v
  simp [hv,hs,he] at h1 h2 h3 h4
  exact ⟨h1,h2,h4,h3⟩

/-- The centered nullities have even dimension at nonsquare D;
    the one-dimensional difference forces complementary sum flags. -/
theorem odd_block_parity (n eU eV a b : ℕ)
    (hu : eU ≤ 1) (hv : eV ≤ 1)
    (h1 : 2*a+eU=n+1) (h2 : 2*b+eV=n) :
    eU+eV=1 ∧ n%2=eV ∧ 2*a=2*((n+1)/2) := by
  omega

end Erdos552

#print axioms Erdos552.odd_signed_negative_count
#print axioms Erdos552.odd_signed_old_norm
#print axioms Erdos552.odd_signed_new_budget
#print axioms Erdos552.odd_signed_inertia_product
#print axioms Erdos552.odd_signed_trace_exclusion
#print axioms Erdos552.odd_signed_rank_growth
#print axioms Erdos552.odd_block_centered_kernel
#print axioms Erdos552.odd_block_centered_defect
#print axioms Erdos552.odd_block_parity
