import TrimCoordinateDensity

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- At least half the normalized mass survives as directions, each with
at least half the input density of genuine heights. The parameterization
may include the fixed physical origin of the marked rectangle. -/
theorem dense_genuine_original_height_fibers {X Y Ω : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Ω]
    (e : Y × X ≃ Ω) (A : Finset Ω) {α : ℝ} (positive : 0<α)
    (mass : α*(Fintype.card Ω:ℝ)≤A.card) :
    ∃ H : Finset Y, α/2*(Fintype.card Y:ℝ)≤H.card ∧
      ∀ h ∈ H, α/2*(Fintype.card X:ℝ)≤(frequencyFiber e A h).card := by
  classical
  let m : ℝ := Fintype.card Y
  let q : ℝ := Fintype.card X
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have card : (Fintype.card Ω:ℝ)=m*q := by
    rw [← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  let good := univ.filter (fun y => α/2*q ≤ ((frequencyFiber e A y).card:ℝ))
  have bar (y : Y) : ((frequencyFiber e A y).card:ℝ) ≤ α/2*q+(if y∈good then 1 else 0)*q := by
    by_cases hy : y∈good
    · rw [if_pos hy,one_mul]
      have cap : ((frequencyFiber e A y).card:ℝ) ≤ q := by
        change ((frequencyFiber e A y).card:ℝ) ≤ (Fintype.card X:ℝ)
        exact_mod_cast (Finset.card_le_univ (frequencyFiber e A y))
      exact cap.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) q0))
    · rw [if_neg hy,zero_mul,add_zero]
      exact le_of_lt (lt_of_not_ge (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have sumA : (∑ y, ((frequencyFiber e A y).card:ℝ))=(A.card:ℝ) := by
    exact_mod_cast sum_frequency_fiber_sizes e A
  have total := Finset.sum_le_sum (s:=univ) (fun y _ => bar y)
  have one : (∑ y : Y, if y∈good then (1:ℝ) else 0)=(good.card:ℝ) := by
    simp
  have marked : (∑ y : Y, (if y∈good then (1:ℝ) else 0)*q)=(good.card:ℝ)*q := by
    rw [← sum_mul,one]
  rw [sumA,sum_add_distrib,marked] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  rw [card] at mass
  have goodMass : α/2*(m*q) ≤ (good.card:ℝ)*q := by
    change (A.card:ℝ) ≤ m*(α/2*q)+(good.card:ℝ)*q at total
    linarith only [mass,total]
  have qp : 0<q := by dsimp only [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card X)
  refine ⟨good,?_,fun h hh => (mem_filter.mp hh).2⟩
  by_contra! small
  have strict := mul_lt_mul_of_pos_right small qp
  dsimp only [m] at goodMass
  linarith only [strict,goodMass]

end E138Regularity.Higher
