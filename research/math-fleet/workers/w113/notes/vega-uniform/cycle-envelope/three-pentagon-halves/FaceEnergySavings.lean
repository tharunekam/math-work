import GraphBilinearTransfer
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace VegaEnergySavings
noncomputable section

variable {I V : Type*} [Fintype I] [Fintype V]

/-- One improved ordered pairing subtracts its product of barycentric weights
times the improvement. This also applies to a diagonal pair. -/
theorem bilinear_pair_saving
    (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) (p : I → ℝ) (x : I → V → ℝ)
    (a b : I) (K δ : ℝ) (hp : ∀ i, 0≤p i) (mass : ∑ i, p i=1)
    (mixed : ∀ i j, B (x i) (x j) ≤ K) (better : B (x a) (x b) ≤ K-δ) :
    B (VegaMixture.mix p x) (VegaMixture.mix p x) ≤ K-(p a*p b)*δ := by
  classical
  let saving (i j : I) : ℝ := if i=a then (if j=b then (p a*p b)*δ else 0) else 0
  have row (i : I) : (∑ j, saving i j) = if i=a then (p a*p b)*δ else 0 := by
    by_cases hi : i=a <;> simp [saving,hi]
  have saved : (∑ i, ∑ j, saving i j) = (p a*p b)*δ := by
    simp_rw [row]
    simp
  have total : (∑ i, ∑ j, (p i*p j)*K) = K := by
    calc
      _ = ∑ i, p i * ((∑ j, p j)*K) := by
        simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      _ = K := by rw [mass,one_mul,← Finset.sum_mul,mass,one_mul]
  have each (i j : I) : (p i*p j)*B (x i) (x j) ≤ (p i*p j)*K-saving i j := by
    by_cases hi : i=a
    · subst i
      by_cases hj : j=b
      · subst j
        have h := mul_le_mul_of_nonneg_left better (mul_nonneg (hp a) (hp b))
        simpa only [saving,if_pos rfl,mul_sub] using h
      · simpa [saving,hj] using mul_le_mul_of_nonneg_left (mixed a j) (mul_nonneg (hp a) (hp j))
    · simpa [saving,hi] using mul_le_mul_of_nonneg_left (mixed i j) (mul_nonneg (hp i) (hp j))
  calc
    _ = ∑ i, ∑ j, (p i*p j)*B (x i) (x j) := VegaMixture.bilinear_mix B p x x
    _ ≤ ∑ i, ∑ j, ((p i*p j)*K-saving i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
    _ = _ := by simp only [Finset.sum_sub_distrib,total,saved]

/-- Unordered graph normalization, valid for any finite adjacency relation. -/
theorem graph_pair_saving (A : V → V → Prop) [DecidableRel A]
    (p : I → ℝ) (x : I → V → ℝ) (a b : I) (K δ : ℝ)
    (hp : ∀ i, 0≤p i) (mass : ∑ i, p i=1)
    (mixed : ∀ i j, VegaTransport.form A (x i) (x j)/2 ≤ K)
    (better : VegaTransport.form A (x a) (x b)/2 ≤ K-δ) :
    VegaTransport.form A (VegaMixture.mix p x) (VegaMixture.mix p x)/2 ≤ K-(p a*p b)*δ := by
  have pair (i j : I) : VegaMixture.adjacencyBilinear A (x i) (x j) ≤ 2*K := by
    change VegaTransport.form A (x i) (x j) ≤ 2*K
    linarith only [mixed i j]
  have improved : VegaMixture.adjacencyBilinear A (x a) (x b) ≤ 2*K-2*δ := by
    change VegaTransport.form A (x a) (x b) ≤ 2*K-2*δ
    linarith only [better]
  have h := bilinear_pair_saving (VegaMixture.adjacencyBilinear A) p x a b (2*K) (2*δ)
    hp mass pair improved
  change VegaTransport.form A (VegaMixture.mix p x) (VegaMixture.mix p x) ≤
    2*K-(p a*p b)*(2*δ) at h
  linarith only [h]

/-- A single strictly cheaper ordered pair forces strictness wherever both
corresponding barycentric weights are positive. -/
theorem graph_pair_strict (A : V → V → Prop) [DecidableRel A]
    (p : I → ℝ) (x : I → V → ℝ) (a b : I) (K : ℝ)
    (hp : ∀ i, 0≤p i) (mass : ∑ i, p i=1)
    (mixed : ∀ i j, VegaTransport.form A (x i) (x j)/2 ≤ K)
    (cheap : VegaTransport.form A (x a) (x b)/2 < K) (ha : 0<p a) (hb : 0<p b) :
    VegaTransport.form A (VegaMixture.mix p x) (VegaMixture.mix p x)/2 < K := by
  let δ := K-VegaTransport.form A (x a) (x b)/2
  have dpos : 0<δ := sub_pos.mpr cheap
  have better : VegaTransport.form A (x a) (x b)/2 ≤ K-δ := by dsimp [δ]; linarith
  exact (graph_pair_saving A p x a b K δ hp mass mixed better).trans_lt
    (sub_lt_self K (mul_pos (mul_pos ha hb) dpos))

/-- A uniform selector of energy at most 3/169 gives this quantitative saving
at its barycentric coordinate in any certified pentagon simplex. -/
theorem uniform_corner_saving (A : V → V → Prop) [DecidableRel A]
    (p : I → ℝ) (x : I → V → ℝ) (a : I) (hp : ∀ i, 0≤p i) (mass : ∑ i, p i=1)
    (mixed : ∀ i j, VegaTransport.form A (x i) (x j)/2 ≤ 1/50)
    (center : VegaTransport.form A (x a) (x a)/2 ≤ 3/169) :
    VegaTransport.form A (VegaMixture.mix p x) (VegaMixture.mix p x)/2 ≤
      1/50-19*(p a)^2/8450 := by
  have h := graph_pair_saving A p x a a (1/50) (19/8450) hp mass mixed
    (by linarith only [center])
  calc
    _ ≤ (1/50 : ℝ)-(p a*p a)*(19/8450) := h
    _ = _ := by ring

end
end VegaEnergySavings
#print axioms VegaEnergySavings.bilinear_pair_saving
#print axioms VegaEnergySavings.graph_pair_strict
#print axioms VegaEnergySavings.uniform_corner_saving
