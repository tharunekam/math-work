import Mathlib

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical
open scoped BigOperators

/-- Any prescribed shape has a physical translate whose original marked
density is at least the global one. Different coordinates of the box
can subsequently use independent intercepts and one common step. -/
theorem original_shifted_grid_density {G J : Type*} [Fintype G] [AddCommGroup G] [Fintype J]
    (S : Finset G) (shape : J→G) {d : ℝ} (density : d*(Fintype.card G:ℝ)≤S.card) :
    ∃ base : G, ∃ marks : Finset J, d*(Fintype.card J:ℝ)≤marks.card ∧
      ∀ z∈marks, base+shape z∈S := by
  classical
  let hits (a : G) := univ.filter (fun z : J => a+shape z∈S)
  have fibers (z : J) : (∑ a : G, if a+shape z∈S then 1 else 0)=S.card := by
    calc
      _ = ∑ a : G, if a∈S then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addRight (shape z)) _ _ (fun _ => rfl)
      _ = _ := by simp [Finset.sum_boole]
  have total : (∑ a : G, (hits a).card)=Fintype.card J*S.card := by
    calc
      _ = ∑ a : G, ∑ z : J, if a+shape z∈S then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        simp [hits,Finset.sum_boole]
      _ = ∑ _z : J, S.card := by rw [Finset.sum_comm]; simp only [fibers]
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨a,_,maximum⟩ := exists_max_image (univ : Finset G) (fun x => (hits x).card) univ_nonempty
  have bound := Finset.sum_le_sum (s:=univ) (fun x _ => maximum x (mem_univ x))
  rw [total,sum_const,card_univ,nsmul_eq_mul] at bound
  have realBound : (Fintype.card J:ℝ)*(S.card:ℝ)≤(Fintype.card G:ℝ)*((hits a).card:ℝ) := by
    exact_mod_cast bound
  have pay := mul_le_mul_of_nonneg_left density (Nat.cast_nonneg (Fintype.card J) : (0:ℝ)≤Fintype.card J)
  refine ⟨a,hits a,?_,fun z hz => (mem_filter.mp hz).2⟩
  apply (mul_le_mul_left (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G) :
    (0:ℝ)<Fintype.card G)).mp
  nlinarith only [realBound,pay]

end E138Regularity.PhysicalProbeSampling
