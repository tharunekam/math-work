import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- The coefficient at zero in the squared magnitude of a normalized
finite Fourier polynomial is its collision mass. Any W-point probability
distribution has collision mass at least 1/W. -/
theorem ambient_finite_fourier_collision {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (mass : ∑ i, w i=1) :
    1≤(Fintype.card ι:ℝ)*∑ i, (w i)^2 := by
  classical
  let n : ℝ := Fintype.card ι
  have pos : 0<n := by dsimp only [n]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card ι)
  have squares : 0≤∑ i, (n*w i-1)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have expand (i) : (n*w i-1)^2=n^2*(w i)^2-2*n*w i+1 := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,mass,mul_one,sum_const,card_univ,
    nsmul_eq_mul] at squares
  change 1≤n*∑ i, (w i)^2
  by_contra! bad
  have strict := mul_lt_mul_of_pos_left bad pos
  change 0≤n^2*(∑ i, (w i)^2)-2*n+n at squares
  nlinarith only [squares,strict]

/-- A small mean for a finite nonnegative ambient Fourier test selects
a frequency outside every previously annihilated relation. Its scalar
mean is controlled by the original zero coefficient alone. -/
theorem ambient_finite_fourier_obstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (W : ι → ℝ) (G : ι → ℂ) (K : Set ι) {σ : ℝ}
    (sp : 0<σ) (positive : ∀ i, 0≤W i) (mass : ∑ i, W i=1)
    (zero : j ∈ K) (atom : σ≤W j) (trivial : ∀ i ∈ K, G i=1)
    (small : (∑ i, W i*(G i).re)≤σ/4) :
    ∃ i, i ∉ K ∧ σ/2≤‖G i‖ := by
  classical
  by_contra missing
  have lower (i : ι) : (if i=j then σ else 0)-W i*(σ/2)≤W i*(G i).re := by
    by_cases eq : i=j
    · subst i
      rw [if_pos rfl,trivial j zero,Complex.one_re,mul_one]
      have nonneg : 0≤W j*(σ/2) := mul_nonneg (positive _) (by positivity)
      linarith only [atom,nonneg]
    · rw [if_neg eq,zero_sub]
      by_cases old : i ∈ K
      · rw [trivial i old,Complex.one_re,mul_one]
        have nonneg := mul_nonneg (positive i) (show 0≤σ/2 by positivity)
        linarith only [nonneg,positive i]
      · have no : ‖G i‖<σ/2 := lt_of_not_ge (fun h => missing ⟨i,old,h⟩)
        have bound : -(G i).re≤‖G i‖ := by simpa using Complex.re_le_norm (-G i)
        have real : -(σ/2)≤(G i).re := by linarith only [no,bound]
        simpa only [mul_neg] using mul_le_mul_of_nonneg_left real (positive i)
  have total := sum_le_sum (s:=univ) (fun i _ => lower i)
  rw [sum_sub_distrib,←sum_mul,mass,one_mul] at total
  have peak : (∑ i, if i=j then σ else 0)=σ := by simp
  rw [peak] at total
  linarith only [total,small,sp]

end E138Regularity.Higher
