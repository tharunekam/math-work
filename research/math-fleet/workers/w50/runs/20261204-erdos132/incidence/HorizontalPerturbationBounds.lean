import HorizontalPerturbation
import ReciprocalSampling

namespace Erdos132.HorizontalPerturbation

open Finset Polynomial
open Erdos132.UniquePlanarDistances (Plane sites upper upper_card)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Polynomial

private theorem quadratic_degree {n : ℕ} (f : Fin n→Plane) (e d : Fin n×Fin n) :
    (law f e-law f d).natDegree ≤ 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have a : (2:ℕ)≠i := by omega
  have b : (1:ℕ)≠i := by omega
  have c : (0:ℕ)≠i := by omega
  simp only [law,coeff_sub,coeff_add,coeff_monomial,a,b,c,if_false,add_zero,sub_zero]

/-- N one-time horizontal coincidences plus two roots per unordered pair of
different distance polynomials give at most N² exceptional real times. -/
theorem bad_card {n : ℕ} (f : Fin n→Plane) : (exceptions f).card ≤ (n.choose 2)^2 := by
  classical
  let N := (upper n).card
  let q (p : Fin N×Fin N) := (law f (which n p.1)-law f (which n p.2)).roots.toFinset
  have cap (p : Fin N×Fin N) : (q p).card≤2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (quadratic_degree f _ _))
  have rootBound : ((upper N).biUnion q).card ≤ (upper N).card*2 := calc
    _ ≤ ∑ x∈upper N, (q x).card := by apply card_biUnion_le
    _ ≤ ∑ _x∈upper N, 2 := sum_le_sum (fun x _ => cap x)
    _ = _ := by simp
  have twice : (upper N).card*2 ≤ N*(N-1) := by
    rw [upper_card,Nat.choose_two_right]
    exact Nat.div_mul_le_self _ _
  have expr (m : ℕ) : m+m*(m-1)=m^2 := by
    cases m with
    | zero => rfl
    | succ k => simp [pow_two,Nat.mul_succ,Nat.add_comm]
  have sig : ((upper n).image (zeroTime f)).card ≤ N := card_image_le
  have total := (card_union_le ((upper n).image (zeroTime f)) ((upper N).biUnion q)).trans
    (Nat.add_le_add sig (rootBound.trans twice))
  change (exceptions f).card ≤ N+N*(N-1) at total
  rw [expr] at total
  simpa only [N,upper_card] using total

theorem movement {n : ℕ} (f : Fin n→Plane) {t : ℝ} (ht : 0≤t) (i : Fin n) :
    dist (position f t i) (f i)=t*speed i := by
  have sq : (dist (position f t i) (f i))^2=(t*speed i)^2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    change ((f i 0+t*speed i)-f i 0)^2+((f i 1+0)-f i 1)^2=(t*speed i)^2
    ring
  have h := congrArg Real.sqrt sq
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_sq (mul_nonneg ht (speed_nonnegative i))] using h

theorem small_motion {n : ℕ} (f : Fin n→Plane) {t ε : ℝ} (ht : 0≤t)
    (small : (n:ℝ)^3*t < ε) (i : Fin n) : dist (position f t i) (f i)<ε := by
  rw [movement f ht i,mul_comm]
  have bound : speed i < (n:ℝ)^3 := by
    change (Erdos132.HorizontalRuler.mark n i.val : ℝ) < (n:ℝ)^3
    exact_mod_cast Erdos132.HorizontalRuler.below_cube n i
  exact (mul_le_mul_of_nonneg_right bound.le ht).trans_lt small

/-- A bounded reciprocal search gives a positive rational perturbation that
keeps every labelled site within ε and realizes the full binomial count. -/
theorem reciprocal_window {n : ℕ} (f : Fin n→Plane) {ε : ℝ} (positive : 0<ε)
    (M : ℕ) (large : (n:ℝ)^3/ε < (M:ℝ)) :
    ∃ k : ℕ, M<k ∧ k≤M+(n.choose 2)^2+1 ∧ (k:ℝ)⁻¹∉exceptions f ∧ 0<(k:ℝ)⁻¹ ∧
      (∀ i, dist (position f (k:ℝ)⁻¹ i) (f i)<ε) ∧
      (rareDistances (sites (position f (k:ℝ)⁻¹))).card=n.choose 2 := by
  obtain ⟨k,low,upper,good,pos,small⟩ := Erdos132.ReciprocalSampling.small_window
    (exceptions f) positive M large
  have size := bad_card f
  exact ⟨k,low,by omega,good,pos,small_motion f pos.le small,full_rare_count f good⟩

/-- The time and the displacement can simultaneously be arbitrarily small,
even for a labelled input with coincident sites. -/
theorem nearby_rational {n : ℕ} (f : Fin n→Plane) {ε : ℝ} (positive : 0<ε) :
    ∃ q : ℚ, 0<q ∧ (q:ℝ)<ε ∧ (q:ℝ)∉exceptions f ∧
      (∀ i, dist (position f (q:ℝ) i) (f i)<ε) ∧
      (rareDistances (sites (position f (q:ℝ)))).card=n.choose 2 := by
  let B : ℝ := (n:ℝ)^3+1
  have nonnegative : 0≤(n:ℝ)^3 := by positivity
  obtain ⟨M,large⟩ := exists_nat_gt (B/ε)
  obtain ⟨k,_,_,good,pos,small⟩ := Erdos132.ReciprocalSampling.small_window
    (exceptions f) positive M large
  let q : ℚ := (k:ℚ)⁻¹
  have realq : (q:ℝ)=(k:ℝ)⁻¹ := by simp [q]
  have kk : 0 < k := Nat.cast_pos.mp (inv_pos.mp pos)
  have qq : 0<q := inv_pos.mpr (Nat.cast_pos.mpr kk)
  have easy : 1≤B := by dsimp [B]; linarith
  have bounded := (mul_le_mul_of_nonneg_right easy pos.le).trans_lt small
  have step : (n:ℝ)^3*(k:ℝ)⁻¹ < ε :=
    (mul_le_mul_of_nonneg_right (show (n:ℝ)^3≤B by dsimp [B]; linarith) pos.le).trans_lt small
  refine ⟨q,qq,?_,?_,?_,?_⟩
  · rw [realq]
    simpa only [one_mul] using bounded
  · rwa [realq]
  · rw [realq]
    exact small_motion f pos.le step
  · rw [realq]
    exact full_rare_count f good

end Erdos132.HorizontalPerturbation
#print axioms Erdos132.HorizontalPerturbation.bad_card
#print axioms Erdos132.HorizontalPerturbation.movement
#print axioms Erdos132.HorizontalPerturbation.small_motion
#print axioms Erdos132.HorizontalPerturbation.reciprocal_window
#print axioms Erdos132.HorizontalPerturbation.nearby_rational
