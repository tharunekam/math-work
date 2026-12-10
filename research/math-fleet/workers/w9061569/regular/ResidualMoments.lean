import Mathlib

open scoped BigOperators
namespace Erdos552

def residualMomentDot {ι : Type*} [Fintype ι] (x y : ι → ℤ) : ℤ :=
  ∑ i, x i * y i

def residualMomentApply {ι : Type*} [Fintype ι] (A : ι → ι → ℤ)
    (x : ι → ℤ) : ι → ℤ := fun i => ∑ j, A i j * x j

def residualMomentDiff {ι : Type*} [DecidableEq ι] (a b : ι) (i : ι) : ℤ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

/-- A symmetric integral matrix is self-adjoint for the finite dot product. -/
theorem residual_moment_selfadjoint {ι : Type*} [Fintype ι]
    (A : ι → ι → ℤ) (hA : ∀ i j, A i j = A j i) (x y : ι → ℤ) :
    residualMomentDot (residualMomentApply A x) y =
      residualMomentDot x (residualMomentApply A y) := by
  classical
  unfold residualMomentDot residualMomentApply
  calc
    (∑ i, (∑ j, A i j * x j) * y i) = ∑ i, ∑ j, A i j * x j * y i := by
      simp only [Finset.sum_mul]
    _ = ∑ j, ∑ i, A i j * x j * y i := Finset.sum_comm
    _ = ∑ j, x j * (∑ i, A j i * y i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hA i j]
      ring

/-- The moment transport identity, with S any commuting operator (in particular a power). -/
theorem residual_moment_transfer {ι : Type*} [Fintype ι]
    (T S P : (ι → ℤ) → (ι → ℤ))
    (hself : ∀ x y, residualMomentDot (T x) y = residualMomentDot x (T y))
    (hcomm : ∀ x, S (T x) = T (S x)) (hsq : ∀ x, T (T x) = P x)
    (x y : ι → ℤ) :
    residualMomentDot (T x) (S (T y)) = residualMomentDot x (P (S y)) := by
  calc
    residualMomentDot (T x) (S (T y)) = residualMomentDot x (T (S (T y))) := hself _ _
    _ = residualMomentDot x (P (S y)) := by rw [hcomm, hsq]

/-- Symmetry of the cross moments of prescribed input and output columns. -/
theorem residual_moment_cross {ι : Type*} [Fintype ι]
    (T S : (ι → ℤ) → (ι → ℤ))
    (hself : ∀ x y, residualMomentDot (T x) y = residualMomentDot x (T y))
    (hcomm : ∀ x, S (T x) = T (S x)) (x y : ι → ℤ) :
    residualMomentDot x (S (T y)) = residualMomentDot (T x) (S y) := by
  rw [hcomm]
  exact (hself x (S y)).symm

/-- A two-endpoint residual's quadratic form uses just four entries of the moment matrix. -/
theorem residual_moment_pair_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ι → ℤ) (a b : ι) :
    residualMomentDot (residualMomentDiff a b)
      (residualMomentApply P (residualMomentDiff a b)) =
        P a a + P b b - P a b - P b a := by
  classical
  have h (i : ι) : residualMomentApply P (residualMomentDiff a b) i =
      P i a - P i b := by
    simp [residualMomentApply, residualMomentDiff, mul_sub, Finset.sum_sub_distrib, mul_ite]
  simp [residualMomentDot, h, residualMomentDiff, sub_mul, Finset.sum_sub_distrib, ite_mul] <;> ring

/-- Equal Gram matrices and symmetric cross products make the plus and minus spans orthogonal. -/
theorem residual_moment_plus_minus {ι : Type*} [Fintype ι]
    (u v x y : ι → ℝ)
    (hgram : (∑ i, u i * x i) = ∑ i, v i * y i)
    (hcross : (∑ i, u i * y i) = ∑ i, v i * x i) :
    (∑ i, (u i + v i) * (x i - y i)) = 0 := by
  simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [hgram, hcross]

/-- Exact endpoint classification of an integral zero-sum vector with squared norm two. -/
theorem residual_moment_energy_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (hz : ∑ i, z i = 0) (hE : ∑ i, (z i)^2 = 2) :
    ∃ a b : ι, a ≠ b ∧ z = residualMomentDiff a b := by
  classical
  have hn : ∃ i, z i ≠ 0 := by
    by_contra! h
    simp [h] at hE
  have hp : ∃ i, 0 < z i := by
    by_contra! h
    obtain ⟨i, hi⟩ := hn
    have hs : -z i ≤ ∑ j, -z j :=
      Finset.single_le_sum (fun j _ => neg_nonneg.mpr (h j)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib, hz, neg_zero] at hs
    have hnpos : z i ≤ 0 := h i
    exact hi (by omega)
  have hm : ∃ i, z i < 0 := by
    by_contra! h
    obtain ⟨i, hi⟩ := hn
    have hs : z i ≤ ∑ j, z j :=
      Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
    rw [hz] at hs
    have hnneg : 0 ≤ z i := h i
    exact hi (by omega)
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hm
  have hab : a ≠ b := by intro e; rw [e] at ha; omega
  have hbound (i : ι) : (z i)^2 ≤ 2 := by
    have hs : (z i)^2 ≤ ∑ j, (z j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    rwa [hE] at hs
  have ha1 : z a = 1 := by
    by_contra h
    have h2 : 2 ≤ z a := by omega
    have h3 := mul_nonneg (show 0 ≤ z a - 2 by omega) (show 0 ≤ z a + 2 by omega)
    nlinarith only [h3, hbound a]
  have hb1 : z b = -1 := by
    by_contra h
    have h2 : z b ≤ -2 := by omega
    have h3 := mul_nonneg_of_nonpos_of_nonpos (show z b - 2 ≤ 0 by omega)
      (show z b + 2 ≤ 0 by omega)
    nlinarith only [h3, hbound b]
  have hsumA : (∑ j ∈ Finset.univ.erase a, (z j)^2) + (z a)^2 = 2 := by
    calc
      _ = ∑ j, (z j)^2 := Finset.sum_erase_add Finset.univ (fun j => (z j)^2) (Finset.mem_univ a)
      _ = 2 := hE
  have hsumB : (∑ j ∈ (Finset.univ.erase a).erase b, (z j)^2) + (z b)^2 =
      ∑ j ∈ Finset.univ.erase a, (z j)^2 :=
    Finset.sum_erase_add (Finset.univ.erase a) (fun j => (z j)^2) (by simp [Ne.symm hab])
  rw [ha1] at hsumA
  rw [hb1] at hsumB
  have hzero : (∑ j ∈ (Finset.univ.erase a).erase b, (z j)^2) = 0 := by
    nlinarith only [hsumA, hsumB]
  refine ⟨a, b, hab, ?_⟩
  funext i
  by_cases hia : i = a
  · subst i
    simp [residualMomentDiff, hab, ha1]
  by_cases hib : i = b
  · subst i
    simp [residualMomentDiff, Ne.symm hab, hb1]
  have hi : (z i)^2 ≤ ∑ j ∈ (Finset.univ.erase a).erase b, (z j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (by simp [hia, hib])
  rw [hzero] at hi
  have hi0 : (z i)^2 = 0 := le_antisymm hi (sq_nonneg _)
  have hz0 : z i = 0 := by simpa [pow_two] using hi0
  simp [residualMomentDiff, hia, hib, hz0]

end Erdos552

#print axioms Erdos552.residual_moment_selfadjoint
#print axioms Erdos552.residual_moment_transfer
#print axioms Erdos552.residual_moment_cross
#print axioms Erdos552.residual_moment_pair_quadratic
#print axioms Erdos552.residual_moment_plus_minus
#print axioms Erdos552.residual_moment_energy_two
