import RamseyGridTransversals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Erdos77Grid

open Finset

noncomputable def hits (N M t : ℕ) (A : Finset (Finset (Vertex N M))) : ℕ := by
  classical
  exact ∑P : Transversal N M t,if (sites P).powersetCard 2⊆A then 1 else 0

private theorem interval_tally {E : Type} [DecidableEq E] (D F : Finset E) :
    (∑A∈D.powerset,if F⊆A then (1:ℕ) else 0)=(Finset.Icc F D).card := by
  rw [Icc_eq_filter_powerset]
  simp

theorem first_total (N M t : ℕ) :
    (∑A∈(freshEdges N M).powerset,hits N M t A)=
      (N.descFactorial t*M.descFactorial t)*2^((freshEdges N M).card-t.choose 2) := by
  classical
  calc
    _ = ∑P : Transversal N M t,∑A∈(freshEdges N M).powerset,if (sites P).powersetCard 2⊆A then 1 else 0 := by
      unfold hits;rw [sum_comm]
    _ = ∑P : Transversal N M t,(Finset.Icc ((sites P).powersetCard 2) (freshEdges N M)).card :=
      sum_congr rfl (fun _ _=>interval_tally _ _)
    _ = _ := total_marked_red_extensions N M t

private theorem hit_square (N M t : ℕ) (A : Finset (Finset (Vertex N M))) :
    (hits N M t A)^2=∑P : Transversal N M t,∑Q : Transversal N M t,
      if ((sites P).powersetCard 2)∪((sites Q).powersetCard 2)⊆A then 1 else 0 := by
  classical
  unfold hits
  rw [Nat.pow_two,sum_mul]
  apply sum_congr rfl
  intro P _
  rw [mul_sum]
  apply sum_congr rfl
  intro Q _
  by_cases hp:(sites P).powersetCard 2⊆A <;> by_cases hq:(sites Q).powersetCard 2⊆A <;>
    simp [hp,hq,union_subset_iff]

noncomputable def jointTotal (N M t : ℕ) : ℕ := by
  classical
  exact ∑P : Transversal N M t,∑Q : Transversal N M t,
    2^((freshEdges N M).card-(t.choose 2+t.choose 2-((sites P)∩(sites Q)).card.choose 2))

theorem second_total (N M t : ℕ) :
    (∑A∈(freshEdges N M).powerset,(hits N M t A)^2)=jointTotal N M t := by
  classical
  simp_rw [hit_square]
  rw [sum_comm]
  unfold jointTotal
  apply sum_congr rfl
  intro P _
  rw [sum_comm]
  apply sum_congr rfl
  intro Q _
  exact (interval_tally _ _).trans (joint_red_extensions P Q)

private theorem support_second_moment {E : Type} (Ω : Finset E) (X : E→ℕ) :
    (∑A∈Ω,X A)^2≤(Ω.filter (fun A=>0<X A)).card*(∑A∈Ω,(X A)^2) := by
  classical
  let S:=Ω.filter (fun A=>0<X A)
  have support (d : ℕ) (pd : 0<d) : (∑A∈S,(X A)^d)=∑A∈Ω,(X A)^d := by
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h:0<X A
    · rw [if_pos h]
    · rw [if_neg h,show X A=0 by omega,Nat.zero_pow (by omega : d≠0)]
  have e1 : (∑A∈S,X A)=∑A∈Ω,X A := by simpa only [pow_one] using support 1 (by decide)
  have e2:=support 2 (by decide)
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℕ)) X
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.mul_one,e1,e2] using cs

/-- The exact finite second-moment certificate bounds the number of
fresh colorings which contain a red transversal. All quantities are
integers and the row and column colors can be chosen arbitrarily. -/
theorem covered_completions (N M t : ℕ) :
    ((N.descFactorial t*M.descFactorial t)*2^((freshEdges N M).card-t.choose 2))^2≤
      ((freshEdges N M).powerset.filter (fun A=>0<hits N M t A)).card*jointTotal N M t := by
  have bound:=support_second_moment (freshEdges N M).powerset (hits N M t)
  rw [first_total,second_total] at bound
  exact bound

end Erdos77Grid

#print axioms Erdos77Grid.first_total
#print axioms Erdos77Grid.second_total
#print axioms Erdos77Grid.covered_completions
