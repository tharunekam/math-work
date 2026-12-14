import Mathlib

namespace Erdos552

theorem template_triangle_count (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (h : ¬ (a = 1 ∧ b = 1 ∧ c = 1)) : a+b+c ≤ 2 := by
  omega

theorem template_triangle_sum {ι : Type*} (s : Finset ι) (a b c : ι → ℕ)
    (ha : ∀ i ∈ s, a i ≤ 1) (hb : ∀ i ∈ s, b i ≤ 1)
    (hc : ∀ i ∈ s, c i ≤ 1)
    (h : ∀ i ∈ s, ¬ (a i = 1 ∧ b i = 1 ∧ c i = 1)) :
    (∑ i ∈ s, (a i+b i+c i)) ≤ 2*s.card := by
  calc
    (∑ i ∈ s, (a i+b i+c i)) ≤ ∑ _i ∈ s, (2 : ℕ) :=
      Finset.sum_le_sum (fun i hi => template_triangle_count (a i) (b i) (c i)
        (ha i hi) (hb i hi) (hc i hi) (h i hi))
    _ = 2*s.card := by simp [Nat.mul_comm]

private theorem cycle_pair_slack (a b x : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ a*b-x*(a+b-1) := by
  by_cases h : a+b-1 ≤ 0
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hx h
    have h2 := mul_nonneg ha hb
    linarith
  · have h1 := mul_nonneg (sub_nonneg.mpr hx') (le_of_not_ge h)
    have h2 := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
    nlinarith only [h1,h2]

noncomputable def cycleEdgeLedger (a b u v : ℝ) : ℝ :=
  (a^2-2*u*a+u+b^2-2*v*b+v)/2+2*a*b-2*(u*b+v*a)+u+v

theorem cycle_edge_ledger_lower (a b u v : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    ((a-v)^2+(b-u)^2)/2 ≤ cycleEdgeLedger a b u v := by
  have hu0 : 0 ≤ u := by rcases hu with h|h <;> rw [h] <;> norm_num
  have hu1 : u ≤ 1 := by rcases hu with h|h <;> rw [h] <;> norm_num
  have hv0 : 0 ≤ v := by rcases hv with h|h <;> rw [h] <;> norm_num
  have hv1 : v ≤ 1 := by rcases hv with h|h <;> rw [h] <;> norm_num
  have h1 := cycle_pair_slack a b u ha ha' hb hb' hu0 hu1
  have h2 := cycle_pair_slack a b v ha ha' hb hb' hv0 hv1
  have h3 : u^2 = u := by rcases hu with h|h <;> rw [h] <;> norm_num
  have h4 : v^2 = v := by rcases hv with h|h <;> rw [h] <;> norm_num
  unfold cycleEdgeLedger
  nlinarith only [h1,h2,h3,h4]

theorem cycle_binary_neighbor_gap (a u v : ℝ)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (hd : u ≠ v) :
    1/2 ≤ (a-u)^2+(a-v)^2 := by
  rcases hu with h|h <;> rcases hv with k|k <;> rw [h,k] at hd ⊢
  · contradiction
  · nlinarith only [sq_nonneg (a-1/2)]
  · nlinarith only [sq_nonneg (a-1/2)]
  · contradiction

theorem cycle_binary_distance_upper (a u : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : u = 0 ∨ u = 1) :
    (a-u)^2 ≤ 1 := by
  rcases hu with h|h <;> rw [h]
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha'),ha']
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha'),ha]

theorem cycle_odd_neighbor_exists (u v w x y : ℝ)
    (h : ¬ (u = v ∧ v = w ∧ w = x ∧ x = y)) :
    u ≠ w ∨ v ≠ x ∨ w ≠ y ∨ x ≠ u ∨ y ≠ v := by
  by_contra hn
  push_neg at hn
  rcases hn with ⟨h1,h2,h3,h4,h5⟩
  apply h
  exact ⟨h4.symm.trans h2.symm, h2.trans (h4.trans h1), h1.symm.trans h4.symm, h4.trans (h1.trans h3)⟩

theorem cycle5_centered_quadratic (a b c d e : ℝ)
    (h : a+b+c+d+e=0) :
    -(5/3)*(a^2+b^2+c^2+d^2+e^2) ≤ 2*(a*b+b*c+c*d+d*e+e*a) := by
  have he : 3*(2*(a*b+b*c+c*d+d*e+e*a))+5*(a^2+b^2+c^2+d^2+e^2)+(a+b+c+d+e)^2 =
      (2*a+b+e)^2+(2*b+a+c)^2+(2*c+b+d)^2+(2*d+c+e)^2+(2*e+d+a)^2 := by ring
  rw [h] at he
  nlinarith only [he,sq_nonneg (2*a+b+e),sq_nonneg (2*b+a+c),sq_nonneg (2*c+b+d),
    sq_nonneg (2*d+c+e),sq_nonneg (2*e+d+a)]

theorem cycle5_rounding_from_centered (m V P : ℝ)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hv : V ≤ 5*m*(1-m))
    (hp : 5*(59/20)*m^2-(43/60)*V ≤ P) :
    5*(59/20)*m-5*(59/20)/3 ≤ P := by
  nlinarith only [hp,hv,sq_nonneg (m-1/2)]

theorem cycle_template_separation :
    (5:ℝ) > 5*(19/20) ∧ (1:ℝ)/25 ≤ 1/25 ∧ (19:ℝ)/500 ≤ 1/25 := by
  norm_num

theorem cycle_template_joint_debit (old actual norm gap δ : ℝ)
    (hδ : 0 ≤ δ) (hgap : 0 ≤ gap)
    (h : old+2*δ*gap-δ^2*norm ≤ actual)
    (hn : 0 < norm) (hd : δ=gap/norm) :
    old+gap^2/norm ≤ actual := by
  subst δ
  have he : 2*(gap/norm)*gap-(gap/norm)^2*norm=gap^2/norm := by
    field_simp
    <;> ring
  linarith only [h,he]

end Erdos552

#print axioms Erdos552.template_triangle_count
#print axioms Erdos552.template_triangle_sum
#print axioms Erdos552.cycle_edge_ledger_lower
#print axioms Erdos552.cycle_binary_neighbor_gap
#print axioms Erdos552.cycle_binary_distance_upper
#print axioms Erdos552.cycle_odd_neighbor_exists
#print axioms Erdos552.cycle5_centered_quadratic
#print axioms Erdos552.cycle5_rounding_from_centered
#print axioms Erdos552.cycle_template_separation
#print axioms Erdos552.cycle_template_joint_debit
