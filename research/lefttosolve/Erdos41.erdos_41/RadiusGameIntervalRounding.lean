module
prelude
public import HeavyIntervalNet

@[expose] public section
namespace Erdos41.RadiusGameIntervalRounding
open HeavyIntervalNet
open scoped BigOperators

private theorem mass_nonneg (atoms : Finset Int) (w : Int → ℝ)
    (positive : ∀ x∈atoms,0≤w x) (I : Interval) : 0≤mass atoms w I := by
  apply Finset.sum_nonneg
  intro x hx
  split
  · exact positive x hx
  · exact le_rfl

/-- Every scale whose cover has mass at least g contains an interval of mass
at least g/d. All scales can use one integer transversal of mass cost at most d. -/
theorem round {J : Type*} (scales : Finset J) (cover : J → Finset Interval)
    (atoms : Finset Int) (w : Int → ℝ) (positive : ∀ x∈atoms,0≤w x)
    (d : Nat) (hd : 0<d) (g : ℝ) (hg : 0<g)
    (valid : ∀ j∈scales,∀ I∈cover j,I.1≤I.2)
    (size : ∀ j∈scales,(cover j).card≤d)
    (dense : ∀ j∈scales,g≤∑ I ∈ cover j,mass atoms w I) :
    ∃ T : Finset Int,(T.card:ℝ)*g≤(d:ℝ)*(∑ x ∈ atoms,w x) ∧
      ∀ j∈scales,∃ t∈T,∃ I∈cover j,Inside I t := by
  classical
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  let R := (scales.biUnion cover).filter (fun I => g/(d:ℝ)≤mass atoms w I)
  have each (j : J) (hj : j∈scales) : ∃ I∈cover j,I∈R := by
    have dj := dense j hj
    have present : (cover j).Nonempty := by
      rcases (cover j).eq_empty_or_nonempty with h|h
      · rw [h,Finset.sum_empty] at dj
        exact False.elim ((not_le_of_gt hg) dj)
      · exact h
    obtain ⟨I,hi,maximal⟩ := (cover j).exists_max_image (mass atoms w) present
    have compared : g≤mass atoms w I*(d:ℝ) := calc
      g ≤ ∑ A ∈ cover j,mass atoms w A := dj
      _ ≤ ∑ _A ∈ cover j,mass atoms w I := Finset.sum_le_sum maximal
      _ = ((cover j).card:ℝ)*mass atoms w I := by simp [nsmul_eq_mul]
      _ ≤ (d:ℝ)*mass atoms w I := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (size j hj)) (mass_nonneg atoms w positive I)
      _ = _ := mul_comm _ _
    exact ⟨I,hi,Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨j,hj,hi⟩,(div_le_iff₀ dp).mpr compared⟩⟩
  obtain ⟨T,budget,hit⟩ := HeavyIntervalNet.finite atoms w positive (g/(d:ℝ))
    (div_nonneg hg.le dp.le) R (by
      intro I hi
      obtain ⟨j,hj,hI⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).1
      exact valid j hj I hI) (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨T,?_,?_⟩
  · have bound := mul_le_mul_of_nonneg_right budget dp.le
    simpa only [mul_assoc,div_mul_cancel₀ g dp.ne',mul_comm (∑ x ∈ atoms,w x) (d:ℝ)]
      using bound
  · intro j hj
    obtain ⟨I,own,inside⟩ := each j hj
    obtain ⟨t,mem,ht⟩ := hit I inside
    exact ⟨t,mem,I,own,ht⟩

/-- A dual distribution on centres with mass g on each true dense set rounds
to at most d/g integer centres. The conclusion records the chosen interval
for every tested radius. -/
theorem dual {J : Type*} (scales : Finset J) (P : J → Finset Int)
    (cover : J → Finset Interval) (atoms : Finset Int) (w : Int → ℝ)
    (positive : ∀ x∈atoms,0≤w x) (probability : (∑ x ∈ atoms,w x)=1)
    (d : Nat) (hd : 0<d) (g : ℝ) (hg : 0<g)
    (valid : ∀ j∈scales,∀ I∈cover j,I.1≤I.2)
    (size : ∀ j∈scales,(cover j).card≤d)
    (covers : ∀ j∈scales,∀ x∈P j,∃ I∈cover j,Inside I x)
    (payoff : ∀ j∈scales,g≤∑ x ∈ atoms,if x∈P j then w x else 0) :
    ∃ T : Finset Int,(T.card:ℝ)*g≤(d:ℝ) ∧
      ∀ j∈scales,∃ t∈T,∃ I∈cover j,Inside I t := by
  classical
  have dense (j : J) (hj : j∈scales) : g≤∑ I ∈ cover j,mass atoms w I := by
    apply (payoff j hj).trans
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x hx
    have nonneg (I : Interval) (_hi : I∈cover j) :
        0≤(if Inside I x then w x else 0) := by
      split
      · exact positive x hx
      · exact le_rfl
    by_cases own : x∈P j
    · obtain ⟨I,hi,on⟩ := covers j hj x own
      simpa only [if_pos own,if_pos on] using (Finset.single_le_sum nonneg hi :
        (if Inside I x then w x else 0)≤∑ A ∈ cover j,if Inside A x then w x else 0)
    · rw [if_neg own]
      exact Finset.sum_nonneg nonneg
  obtain ⟨T,budget,hit⟩ := round scales cover atoms w positive d hd g hg valid size dense
  exact ⟨T,by simpa [probability] using budget,hit⟩

end Erdos41.RadiusGameIntervalRounding
#print axioms Erdos41.RadiusGameIntervalRounding.round
#print axioms Erdos41.RadiusGameIntervalRounding.dual
