import ThinActualPrimeAxisCost

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical
open scoped BigOperators

/-- After discarding all original sites in a row of density at most one
fifth on any chosen axis, at least d - n(1-d)/4 of the complete n-box
remains. Membership of each retained site is still tested in the original
set S, so sparse deleted rows do not create a second round of pruning. -/
theorem prune_all_thin_original_axes {p n : ℕ} [Fact p.Prime] (S : Finset (Fin n → Fin p))
    {d : ℝ} (mass : d*(Fintype.card (Fin n → Fin p):ℝ)≤S.card) :
    ∃ U⊆S, (d-(n:ℝ)/4*(1-d))*(Fintype.card (Fin n → Fin p):ℝ)≤U.card ∧
      ∀ w∈U, ∀ i, (p:ℝ)/5<((physicalPrimeRow S w i).card:ℝ) := by
  classical
  let A : ℝ := Fintype.card (Fin n → Fin p)
  let K := (p:ℝ)/5
  let B (i : Fin n) := S.filter (fun w => ((physicalPrimeRow S w i).card:ℝ)≤K)
  let allBad := univ.biUnion B
  have kp : 0<K := div_pos (by exact_mod_cast (Fact.out : p.Prime).pos) (by norm_num)
  have cost (i : Fin n) : 4*((B i).card:ℝ)≤A-(S.card:ℝ) := by
    apply (mul_le_mul_left kp).mp
    calc
      _ = ((p:ℝ)-K)*((B i).card:ℝ) := by dsimp only [K]; ring
      _ ≤ _ := thin_actual_prime_axis_cost S i K kp.le
  have scaled := Finset.sum_le_sum (s:=univ) (fun i _ => cost i)
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at scaled
  have size : (allBad.card:ℝ)≤∑ i : Fin n, ((B i).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (univ.biUnion B).card≤∑ i : Fin n,(B i).card)
  have charge : 4*(allBad.card:ℝ)≤(n:ℝ)*(A-(S.card:ℝ)) :=
    (mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ)≤4)).trans scaled
  have inside : allBad⊆S := by
    intro w hw
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp hi).1
  let U := S \ allBad
  have parts : (U.card:ℝ)+(allBad.card:ℝ)=(S.card:ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card inside)
  refine ⟨U,Finset.sdiff_subset,?_,?_⟩
  · have scaledMass := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg n : (0:ℝ)≤n)
    change (d-(n:ℝ)/4*(1-d))*A≤_
    change d*A≤(S.card:ℝ) at mass
    change (n:ℝ)*(d*A)≤_ at scaledMass
    nlinarith only [mass,scaledMass,charge,parts]
  · intro w hw i
    obtain ⟨member,safe⟩ := Finset.mem_sdiff.mp hw
    apply lt_of_not_ge
    intro small
    exact safe (Finset.mem_biUnion.mpr ⟨i,mem_univ _,Finset.mem_filter.mpr ⟨member,small⟩⟩)

end E138Regularity.PhysicalProbeSampling
