import AnchorRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace VegaInvariantInterpolation

noncomputable section

variable {V J : Type*} [Fintype V] [Fintype J]

def mix (p : J → ℝ) (x : J → V → ℝ) (v : V) : ℝ := ∑ j, p j * x j v

theorem mix_mass (p : J → ℝ) (one : (∑ j, p j) = 1)
    (x : J → V → ℝ) (m : ℝ) (mass : ∀ j, (∑ v, x j v) = m) :
    (∑ v, mix p x v) = m := by
  calc
    _ = ∑ j, ∑ v, p j * x j v := Finset.sum_comm
    _ = ∑ j, p j * m := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, mass j]
    _ = _ := by rw [← Finset.sum_mul, one, one_mul]

private theorem mix_box (p : J → ℝ) (positive : ∀ j, 0 ≤ p j)
    (x c : J → V → ℝ) (box : ∀ j v, 0 ≤ x j v ∧ x j v ≤ c j v) (v : V) :
    0 ≤ mix p x v ∧ mix p x v ≤ mix p c v :=
  ⟨Finset.sum_nonneg fun j _ => mul_nonneg (positive j) (box j v).1,
   Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (box j v).2 (positive j)⟩

private theorem form_mix_left (A : V → V → Prop) [DecidableRel A]
    (p : J → ℝ) (x : J → V → ℝ) (y : V → ℝ) :
    VegaTransport.form A (mix p x) y = ∑ k, p k * VegaTransport.form A (x k) y := by
  unfold VegaTransport.form mix
  calc
    _ = ∑ i, ∑ j, ∑ k, p k * (if A i j then x k i*y j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : A i j <;> simp [e, Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ k, ∑ j, p k * (if A i j then x k i*y j else 0) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, p k * (if A i j then x k i*y j else 0) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

private theorem form_mix_right (A : V → V → Prop) [DecidableRel A]
    (p : J → ℝ) (x : V → ℝ) (y : J → V → ℝ) :
    VegaTransport.form A x (mix p y) = ∑ k, p k * VegaTransport.form A x (y k) := by
  unfold VegaTransport.form mix
  calc
    _ = ∑ i, ∑ j, ∑ k, p k * (if A i j then x i*y k j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : A i j
      · simp only [if_pos e, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · simp [e]
    _ = ∑ i, ∑ k, ∑ j, p k * (if A i j then x i*y k j else 0) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, p k * (if A i j then x i*y k j else 0) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- Interpret a finite simplex of real half selectors from its pairwise
unordered cross energies. This can be instantiated on the original Vertex type. -/
theorem policy_leaf (A : V → V → Prop) [DecidableRel A]
    (p : J → ℝ) (positive : ∀ j, 0 ≤ p j) (one : (∑ j,p j) = 1)
    (c x : J → V → ℝ) (box : ∀ j v, 0 ≤ x j v ∧ x j v ≤ c j v)
    (mass : ∀ j, (∑ v, x j v) = 1/2) (K : ℝ)
    (cross : ∀ i j, VegaTransport.form A (x i) (x j) / 2 ≤ K) :
    (∀ v, 0 ≤ mix p x v ∧ mix p x v ≤ mix p c v) ∧
    (∑ v, mix p x v) = 1/2 ∧ VegaTransport.form A (mix p x) (mix p x)/2 ≤ K := by
  refine ⟨mix_box p positive x c box, mix_mass p one x _ mass, ?_⟩
  have upper : VegaTransport.form A (mix p x) (mix p x) ≤ 2*K := by
    calc
      _ = ∑ i, p i * (∑ j, p j * VegaTransport.form A (x i) (x j)) := by
        rw [form_mix_left]
        apply Finset.sum_congr rfl
        intro i _
        rw [form_mix_right]
      _ ≤ ∑ i, p i * (∑ j, p j * (2*K)) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (positive i)
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (positive j)
        linarith only [cross i j]
      _ = 2*K := by
        simp only [← Finset.sum_mul, one, one_mul]
  linarith only [upper]

/-- A closed L1 ball around a fixed anchor containing all corners also
contains their barycentric mixtures, with the same radius. -/
theorem distance_to_mix (p : J → ℝ) (positive : ∀ j, 0 ≤ p j) (one : (∑ j,p j)=1)
    (c : J → V → ℝ) (center : V → ℝ) (R : ℝ)
    (corners : ∀ j, (∑ v, |center v - c j v|) ≤ R) :
    (∑ v, |center v - mix p c v|) ≤ R := by
  have diff (v : V) : center v - mix p c v = ∑ j, p j * (center v - c j v) := by
    simp only [mix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul]
  have point (v : V) : |center v - mix p c v| ≤ ∑ j, p j * |center v-c j v| := by
    rw [diff]
    calc
      _ ≤ ∑ j, |p j * (center v - c j v)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (positive j)]
  calc
    _ ≤ ∑ v, ∑ j, p j * |center v-c j v| := Finset.sum_le_sum fun v _ => point v
    _ = ∑ j, ∑ v, p j * |center v-c j v| := Finset.sum_comm
    _ = ∑ j, p j * (∑ v, |center v-c j v|) := by simp only [Finset.mul_sum]
    _ ≤ ∑ j, p j*R := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (corners j) (positive j)
    _ = R := by rw [← Finset.sum_mul, one, one_mul]

/-- The ordered graph transfer and its half-L1 capacity deficit yield an
unordered loss of at most R/4 at every point of the cell. -/
theorem transfer_leaf (A : V → V → Prop) [DecidableRel A]
    (p : J → ℝ) (positive : ∀ j, 0≤p j) (one : (∑ j,p j)=1)
    (c : J → V → ℝ) (nonneg : ∀ j v, 0≤c j v) (mass : ∀ j, (∑ v,c j v)=1)
    (center s : V → ℝ) (center_mass : (∑ v,center v)=1)
    (box : ∀ v, 0≤s v ∧ s v≤center v) (half : (∑ v,s v)=1/2)
    (R K : ℝ) (corners : ∀ j, (∑ v, |center v-c j v|)≤R)
    (budget : VegaTransport.form A s s/2 + R/4 ≤ K) :
    ∃ t : V → ℝ, (∀ v, 0≤t v ∧ t v≤mix p c v) ∧ (∑ v,t v)=1/2 ∧
      VegaTransport.form A t t/2 ≤ K := by
  have target_mass := mix_mass p one c 1 mass
  have target_nonneg (v : V) : 0≤mix p c v :=
    Finset.sum_nonneg fun j _ => mul_nonneg (positive j) (nonneg j v)
  obtain ⟨t,fit,hm,cost⟩ := VegaTransport.transfer A s (mix p c) (fun v => (box v).1)
    target_nonneg half target_mass
  have loss := VegaTransport.deficit_le_half_l1 center (mix p c) s (fun v => (box v).2) center_mass target_mass
  have radius := distance_to_mix p positive one c center R corners
  exact ⟨t,fit,hm,by linarith only [cost,loss,radius,budget]⟩

/-- Strict margin in the literal policy test. d is the cell denominator. -/
theorem policy_scale {B d : ℝ} (pos : 0<d) (test : 20*B+1≤3*d*d) :
    B/(8*d*d) ≤ 3/160-1/(160*d*d) := by
  have left : B/(8*d*d) = (20*B)/(160*d*d) := by field_simp [pos.ne'] <;> ring
  have right : 3/160-1/(160*d*d) = (3*d*d-1)/(160*d*d) := by field_simp [pos.ne'] <;> ring
  rw [left,right]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) pos.le) pos.le)
  linarith only [test]

/-- Strict margin in the literal transfer test. z is the selector denominator
and the full normalized L1 radius is 2*L/z. -/
theorem transfer_scale {e L z : ℝ} (pos : 0<z) (test : 160*(e+L*z)+1≤6*z*z) :
    e/(2*z*z)+(2*L/z)/4 ≤ 3/160-1/(320*z*z) := by
  have left : e/(2*z*z)+(2*L/z)/4 = 160*(e+L*z)/(320*z*z) := by field_simp [pos.ne'] <;> ring
  have right : 3/160-1/(320*z*z) = (6*z*z-1)/(320*z*z) := by field_simp [pos.ne'] <;> ring
  rw [left,right]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) pos.le) pos.le)
  linarith only [test]

end
end VegaInvariantInterpolation
#print axioms VegaInvariantInterpolation.policy_leaf
#print axioms VegaInvariantInterpolation.distance_to_mix
#print axioms VegaInvariantInterpolation.transfer_leaf
#print axioms VegaInvariantInterpolation.policy_scale
#print axioms VegaInvariantInterpolation.transfer_scale
