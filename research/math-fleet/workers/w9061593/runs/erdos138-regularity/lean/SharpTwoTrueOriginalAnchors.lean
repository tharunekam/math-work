import ExactOriginalAnchorIncidence

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical
open scoped BigOperators

/-- A direct finite double count retains at least d cubed divided by two
of the full physical box, with two distinct true heights fixed for all
retained sites. The only size condition is d cubed times the height
cardinality at least two. -/
theorem sharp_two_true_anchors {X H : Type*} [Fintype X] [Nonempty X] [Fintype H] [Nonempty H]
    (S : Finset (X × H)) {d : ℝ} (dp : 0<d)
    (mass : d*(Fintype.card X:ℝ)*(Fintype.card H:ℝ)≤S.card)
    (room : 2≤d^3*(Fintype.card H:ℝ)) :
    ∃ s t : H, s≠t ∧ ∃ T : Finset (X × H), (d^3/2)*(Fintype.card X:ℝ)*(Fintype.card H:ℝ)≤T.card ∧
      ∀ w∈T, w∈S ∧ (w.1,s)∈S ∧ (w.1,t)∈S := by
  classical
  let u (x : X) : ℝ := (originalAnchorRow S x).card
  let J : ℝ := Fintype.card H
  let N : ℝ := Fintype.card X
  let B := (univ : Finset H).offDiag
  let goal := (d^3/2)*N*J
  have jp : 0<J := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card H)
  have np : 0<N := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card X)
  have gp : 0<goal := by dsimp only [goal]; positivity
  have all : (S.card:ℝ)=∑ x : X,u x := by
    simpa only [u,sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using original_row_sum S (fun _ => 1)
  have den : N*(d*J)≤∑ x : X,u x := by
    rw [←all]
    change N*(d*J)≤_
    calc
      _ = d*N*J := by ring
      _ ≤ _ := mass
  have bound (x : X) : u x≤J := by
    change ((originalAnchorRow S x).card:ℝ)≤(Fintype.card H:ℝ)
    exact_mod_cast Finset.card_le_univ (originalAnchorRow S x)
  have lower := distinct_anchor_third_moment u dp.le jp.le (fun _ => Nat.cast_nonneg _) bound den room
  have equality : (∑ a∈B, ((originalPairSites S a).card:ℝ))=∑ x : X,(u x)^2*(u x-1) :=
    original_distinct_pair_incidence S
  have enough : goal*J^2≤∑ a∈B, ((originalPairSites S a).card:ℝ) := by
    rw [equality]
    calc
      _ = (d^3/2)*N*J^3 := by dsimp only [goal]; ring
      _ ≤ _ := lower
  have nonempty : B.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sum_empty] at enough
    exact (mul_pos gp (sq_pos_of_pos jp)).not_ge enough
  have cap : (B.card:ℝ)≤J^2 := by
    have small : B.card≤Fintype.card (H × H) := card_le_univ B
    simpa only [J,Fintype.card_prod,Nat.cast_mul,pow_two] using (Nat.cast_le (α:=ℝ)).mpr small
  have picked : ∃ a∈B, goal≤((originalPairSites S a).card:ℝ) := by
    by_contra! no
    have strict := Finset.sum_lt_sum_of_nonempty nonempty (fun a ha => no a ha)
    rw [sum_const,nsmul_eq_mul] at strict
    have upper := mul_le_mul_of_nonneg_right cap gp.le
    nlinarith only [enough,strict,upper]
  obtain ⟨a,ha,large⟩ := picked
  exact ⟨a.1,a.2,(Finset.mem_offDiag.mp ha).2.2,originalPairSites S a,large,
    fun w hw => mem_filter.mp hw⟩

end E138Regularity.PhysicalProbeSampling
