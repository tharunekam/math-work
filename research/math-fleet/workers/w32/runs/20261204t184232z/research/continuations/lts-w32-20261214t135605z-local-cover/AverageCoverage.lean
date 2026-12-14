import FormalConjectures.ErdosProblems.«661»

namespace W32AverageCoverage

open scoped BigOperators

theorem sum_pointwise {ι : Type*} (s : Finset ι)
    (k a b ell : ι → ℝ) (S : ℝ)
    (h : ∀ i ∈ s, k i * a i ≤ k i * b i + S + ell i) :
    (∑ i ∈ s, k i * a i) ≤
      (∑ i ∈ s, k i * b i) + (s.card : ℝ) * S + ∑ i ∈ s, ell i := by
  calc
    _ ≤ ∑ i ∈ s, (k i * b i + S + ell i) := Finset.sum_le_sum h
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

theorem positive_subset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, f i) ≤ C) :
    (∑ i ∈ s, max 0 (f i)) ≤ C := by
  classical
  calc
    _ = ∑ i ∈ s.filter (fun i => 0 ≤ f i), f i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : 0 ≤ f i
      · simp [hp, max_eq_right hp]
      · simp [hp, max_eq_left (le_of_not_ge hp)]
    _ ≤ C := h _ (Finset.filter_subset _ _)

theorem uniform_average_bound (N K A S ell W : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hW : A/2 ≤ W) (hell : ell ≤ A) (hAS : A ≤ S)
    (h : N*W ≤ K*(S+ell)) :
    N*A ≤ 4*K*S := by
  have h1 := mul_le_mul_of_nonneg_left hW hN
  have h2 : S+ell ≤ 2*S := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hK
  nlinarith only [h1, h, h3]

theorem mismatch_rate (a b : ℝ) :
    a*(1-b)+(1-a)*b = (1-(2*a-1)*(2*b-1))/2 := by ring

theorem mismatch_half (a b : ℝ) (h : (2*a-1)*(2*b-1) ≤ 0) :
    1/2 ≤ a*(1-b)+(1-a)*b := by
  rw [mismatch_rate]
  linarith

end W32AverageCoverage

namespace W32AffineSingletonWitness

def A : Finset (ℤ × ℤ) := {(-711,219),(-1544,-58),(434,-630),(-378,-1249),(722,1193),(-733,287),(4,803),(351,1647),(48,-619),(148,275),(319,-688),(1225,767),(598,996),(-1310,-344),(-519,-514),(-612,-144)}
def B : Finset (ℤ × ℤ) := {(585,866),(-525,1145),(-662,-579),(150,40),(1143,342),(356,223),(948,506),(898,903),(-696,-72),(-796,-966),(-834,-752),(374,1188),(1126,235),(-214,803),(-335,689),(-1261,503)}
def sq (a b : ℤ × ℤ) : ℤ :=
    (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def zeroCount (p : ℤ) : ℕ :=
    ((A.product B).filter (fun z => sq z.1 z.2 % p = 0)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette : A.card=16 ∧ B.card=16 ∧ Disjoint A B ∧
    labels.card=182 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem zero_counts : zeroCount 7 = 128 ∧ zeroCount 13 = 128 ∧
    zeroCount 109 = 128 ∧ zeroCount 127 = 128 := by decide

set_option maxRecDepth 10000 in
theorem strict_power_certificate :
    (1259713:ℕ)^20 * 3^12 > 9909652^16 * 19^12 := by decide

end W32AffineSingletonWitness
