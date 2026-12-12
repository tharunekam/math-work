import Mathlib

open scoped BigOperators

namespace Erdos552

/-- Positive nonexceptional spectral contribution. -/
theorem shifted_inertia_positive_term (a l : ℝ) (hl : 0 ≤ l) (hla : l ≤ a) :
    |l*(l-a)| ≤ a*(a-l) := by
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hla))]
  nlinarith only [sq_nonneg (a-l)]

/-- Negative eigenvalues give exactly their second and first moments. -/
theorem shifted_inertia_negative_term (a l : ℝ) (ha : 0 ≤ a) (hl : l ≤ 0) :
    |l*(l-a)| = l^2-a*l := by
  rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hl (by linarith))]
  ring

/-- A possible exceptional positive eigenvalue costs at most S²-a². -/
theorem shifted_inertia_top_term (a S l : ℝ) (ha : 0 ≤ a) (has : a ≤ S)
    (hl : 0 ≤ l) (hls : l ≤ S) :
    |l*(l-a)| ≤ a*(a-l)+(S^2-a^2) := by
  by_cases h : l ≤ a
  · have h1 := shifted_inertia_positive_term a l hl h
    have h2 : 0 ≤ S^2-a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr has) (by linarith : 0 ≤ S+a)]
    linarith only [h1,h2]
  · rw [abs_of_nonneg (mul_nonneg hl (by linarith))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hls) (by linarith : 0 ≤ S+l)]

/-- Both positive-inertia bounds, for an arbitrary finite positive and negative
spectral ledger with one designated positive eigenvalue. Zero eigenvalues
are omitted. The sums may be indexed by different finite types. -/
theorem shifted_inertia_finite_budgets {ι κ : Type*}
    (P : Finset ι) (N : Finset κ) (u : ι → ℝ) (v : κ → ℝ)
    (a S top tr : ℝ) (ha : 0 ≤ a) (has : a ≤ S)
    (hp : ∀ i ∈ P, 0 ≤ u i ∧ u i ≤ a)
    (hn : ∀ i ∈ N, -S ≤ v i ∧ v i ≤ 0)
    (ht0 : 0 ≤ top) (htS : top ≤ S)
    (htr : tr = (∑ i ∈ P, u i)+(∑ i ∈ N, v i)+top) :
    let E := (∑ i ∈ P, |u i*(u i-a)|)+(∑ i ∈ N, |v i*(v i-a)|)+|top*(top-a)|
    E ≤ a*(a*((P.card:ℝ)+1)-tr)+S^2*(N.card:ℝ)+(S^2-a^2) ∧
    E ≤ (a+S)*(a*((P.card:ℝ)+1)-tr)+S*(S-a)+(S^2-a^2) := by
  let E := (∑ i ∈ P, |u i*(u i-a)|)+(∑ i ∈ N, |v i*(v i-a)|)+|top*(top-a)|
  let W := ∑ i ∈ N, (v i)^2
  let V := -(∑ i ∈ N, v i)
  change E ≤ _ ∧ E ≤ _
  have hpos : (∑ i ∈ P, |u i*(u i-a)|) ≤ a*(a*(P.card:ℝ)-∑ i ∈ P, u i) := by
    calc
      _ ≤ ∑ i ∈ P, a*(a-u i) :=
        Finset.sum_le_sum fun i hi => shifted_inertia_positive_term a (u i) (hp i hi).1 (hp i hi).2
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        simp [nsmul_eq_mul, mul_comm]
  have hneg : (∑ i ∈ N, |v i*(v i-a)|) = W-a*(∑ i ∈ N, v i) := by
    calc
      _ = ∑ i ∈ N, ((v i)^2-a*v i) :=
        Finset.sum_congr rfl (fun i hi => shifted_inertia_negative_term a (v i) ha (hn i hi).2)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have htop := shifted_inertia_top_term a S top ha has ht0 htS
  have hmain : E ≤ a*(a*((P.card:ℝ)+1)-tr)+W+(S^2-a^2) := by
    rw [htr]
    dsimp only [E]
    nlinarith only [hpos,hneg,htop]
  have hS0 : 0 ≤ S := le_trans ha has
  have hw1 : W ≤ S^2*(N.card:ℝ) := by
    calc
      W ≤ ∑ i ∈ N, S^2 := by
        apply Finset.sum_le_sum
        intro i hi
        nlinarith only [mul_nonneg (by linarith [(hn i hi).1] : 0 ≤ S+v i)
          (by linarith [(hn i hi).2] : 0 ≤ S-v i)]
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hw2 : W ≤ S*V := by
    calc
      W ≤ ∑ i ∈ N, S*(-v i) := by
        apply Finset.sum_le_sum
        intro i hi
        nlinarith only [mul_nonneg (by linarith [(hn i hi).1] : 0 ≤ S+v i)
          (neg_nonneg.mpr (hn i hi).2)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_neg_distrib]
  have hps : (∑ i ∈ P, u i) ≤ a*(P.card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ P, a := Finset.sum_le_sum fun i hi => (hp i hi).2
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hv : V ≤ a*((P.card:ℝ)+1)-tr+(S-a) := by
    dsimp only [V]
    rw [htr]
    nlinarith only [hps,htS]
  have hw3 := mul_le_mul_of_nonneg_left hv hS0
  constructor
  · linarith only [hmain,hw1]
  · nlinarith only [hmain,hw2,hw3]

end Erdos552

#print axioms Erdos552.shifted_inertia_positive_term
#print axioms Erdos552.shifted_inertia_negative_term
#print axioms Erdos552.shifted_inertia_top_term
#print axioms Erdos552.shifted_inertia_finite_budgets
