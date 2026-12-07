import CubicFreezing

namespace E138Regularity.Cubic

open Finset E138Regularity.CubicFreezing
open scoped BigOperators

/-- Absolute correlation and signed discrepancy can be estimated together.
The signed terms then cancel across all translates. -/
theorem phase_cell {ι : Type*} (S : Finset ι) (f : ι → ℝ) (z : ι → ℂ)
    {c : ℂ} (unit : ‖c‖=1) {ε g : ℝ} (hg : 0 ≤ g)
    (bounded : ∀ i ∈ S, |f i| ≤ 1) (close : ∀ i ∈ S, ‖z i-c‖ ≤ ε)
    (noGain : ∑ i ∈ S, f i ≤ g*(S.card:ℝ)) :
    ‖∑ i ∈ S, (f i:ℂ)*z i‖ + ∑ i ∈ S, f i ≤ (2*g+ε)*(S.card:ℝ) := by
  have split : ∑ i ∈ S, (f i:ℂ)*z i =
      ((∑ i ∈ S, f i : ℝ):ℂ)*c + ∑ i ∈ S, (f i:ℂ)*(z i-c) := by
    rw [Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have error : ‖∑ i ∈ S, (f i:ℂ)*(z i-c)‖ ≤ ε*(S.card:ℝ) := calc
    _ ≤ ∑ i ∈ S, ‖(f i:ℂ)*(z i-c)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, ε := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bounded i hi)).trans (close i hi)
    _ = _ := by simp [mul_comm]
  have modulated : ‖∑ i ∈ S, (f i:ℂ)*z i‖ ≤ |∑ i ∈ S, f i| + ε*(S.card:ℝ) := by
    rw [split]
    apply (norm_add_le _ _).trans
    simpa only [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs] using
      (add_le_add (le_refl |∑ i ∈ S, f i|) error)
  have g0 := mul_nonneg hg (Nat.cast_nonneg (α:=ℝ) S.card)
  by_cases pos : 0 ≤ ∑ i ∈ S, f i
  · rw [abs_of_nonneg pos] at modulated
    linarith
  · rw [abs_of_neg (lt_of_not_ge pos)] at modulated
    linarith

private theorem sum_frozen_partition {ι V : Type*} [Fintype ι] [AddCommMonoid V]
    (f : ℕ → V) (N : ℕ) (b r m : ι → ℕ)
    (bound : ∀ i j, j < m i → b i + j*r i < N)
    (cover : ∀ j, j < N → ∃ i u, u < m i ∧ b i+u*r i=j)
    (unique : ∀ (i i' : ι) (u v : ℕ), u < m i → v < m i' → b i+u*r i=b i'+v*r i' → i=i' ∧ u=v) :
    (∑ i, ∑ j ∈ range (m i), f (b i+j*r i)) = ∑ j ∈ range N, f j := by
  classical
  rw [sum_sigma']
  refine sum_bij (fun p _ => b p.1+p.2*r p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact mem_range.mpr (bound _ _ (mem_range.mp (mem_sigma.mp hp).2))
  · rintro ⟨i,u⟩ h ⟨i',v⟩ h' e
    obtain ⟨rfl,rfl⟩ := unique i i' u v (mem_range.mp (mem_sigma.mp h).2)
      (mem_range.mp (mem_sigma.mp h').2) e
    rfl
  · intro j hj
    obtain ⟨i,u,hu,e⟩ := cover j (mem_range.mp hj)
    exact ⟨⟨i,u⟩,mem_sigma.mpr ⟨mem_univ _,mem_range.mpr hu⟩,e⟩

/-- A frozen partition gives a correlation bound in a single retained integer
piece, assuming every sufficiently long cell satisfies the stated density cap. -/
theorem bound_frozen_piece (f : ℕ → ℝ) (z : ℕ → ℂ) (N : ℕ) (floor g ε : ℝ)
    (hg : 0 ≤ g) (bounded : ∀ i < N, |f i| ≤ 1)
    (frozen : Partition N (fun b r m => floor ≤ (m:ℝ) ∧ ∃ c : ℂ, ‖c‖=1 ∧
      ∀ j, j < m → ‖z (b+j*r) - c‖ ≤ ε))
    (noGain : ∀ b r m : ℕ, 0 < r → 0 < m →
      (∀ j < m, b+j*r<N) → floor ≤ (m:ℝ) →
      (∑ j ∈ range m, f (b+j*r)) ≤ g*(m:ℝ)) :
    ‖∑ i ∈ range N, (f i:ℂ)*z i‖ + ∑ i ∈ range N, f i ≤ (2*g+ε)*(N:ℝ) := by
  classical
  obtain ⟨ι,hι,b,r,m,properties,bound,cover,unique⟩ := frozen
  let : Fintype ι := hι
  let D (i : ι) : ℝ := ∑ j ∈ range (m i), f (b i+j*r i)
  let Z (i : ι) : ℂ := ∑ j ∈ range (m i), (f (b i+j*r i):ℂ)*z (b i+j*r i)
  have estimate (i : ι) : ‖Z i‖+D i ≤ (2*g+ε)*(m i:ℝ) := by
    obtain ⟨hr,hm,hl,c,hc,near⟩ := properties i
    have small := noGain (b i) (r i) (m i) hr hm (bound i) hl
    have cell := phase_cell (range (m i)) (fun j => f (b i+j*r i))
      (fun j => z (b i+j*r i)) hc hg
      (fun j hj => bounded _ (bound i j (mem_range.mp hj)))
      (fun j hj => near j (mem_range.mp hj)) (by simpa only [card_range] using small)
    simpa only [card_range] using cell
  have cardinal : (∑ i, (m i:ℝ)) = (N:ℝ) := by
    simpa using sum_frozen_partition (fun _ => (1:ℝ)) N b r m bound cover unique
  have dsum : (∑ i, D i) = ∑ j ∈ range N, f j := sum_frozen_partition f N b r m bound cover unique
  have zsum : (∑ i, Z i) = ∑ j ∈ range N, (f j:ℂ)*z j :=
    sum_frozen_partition (fun j => (f j:ℂ)*z j) N b r m bound cover unique
  rw [← dsum,← zsum]
  calc
    _ ≤ (∑ i, ‖Z i‖) + ∑ i, D i := add_le_add (norm_sum_le _ _) le_rfl
    _ = ∑ i, (‖Z i‖+D i) := sum_add_distrib.symm
    _ ≤ ∑ i, (2*g+ε)*(m i:ℝ) := sum_le_sum (fun i _ => estimate i)
    _ = _ := by rw [← mul_sum,cardinal]

end E138Regularity.Cubic
