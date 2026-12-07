import SingletonDistanceField
import Mathlib.Tactic

namespace Erdos132.SingletonDistanceField
open Finset

/-- Fix the endpoints of one marked pair. Every nonzero height belongs to one of
their two horizontal lines. The only inputs are the common changed product and
membership of each squared height in the frozen subfield. -/
theorem three_heights (F : Subfield ℝ) {u v w : ℝ} (outside : u*v∉F)
    (square : w^2∈F) (first : u*w∉F → u*w=u*v) (second : v*w∉F → v*w=u*v) :
    w=0 ∨ w=u ∨ w=v := by
  by_cases wz : w=0
  · exact Or.inl wz
  have u0 : u≠0 := fun z => outside (by simp [z])
  have v0 : v≠0 := fun z => outside (by simp [z])
  by_cases fw : u*w∈F
  · by_cases sw : v*w∈F
    · exfalso
      apply outside
      have h := F.div_mem (F.mul_mem fw sw) square
      have e : (u*w*(v*w))/w^2=u*v := by
        field_simp [wz]
        <;> ring
      rwa [e] at h
    · exact Or.inr (Or.inl (mul_left_cancel₀ v0 ((second sw).trans (mul_comm u v))))
  · exact Or.inr (Or.inr (mul_left_cancel₀ u0 (first fw)))

/-- The equality of the actual marked length makes the difference of any two
marked height products an element of the frozen field. -/
theorem common_product (F : Subfield ℝ) {s c d u v : ℝ}
    (scale : s∈F) (positive : s≠0) (hc : c∈F) (hd : d∈F)
    (hu : u^2∈F) (hv : v^2∈F) (notIn : u∉F)
    (same : c-2*s*u=d-2*s*v) : u=v := by
  refine equal_height_products F hu hv ?_ notIn
  have h := F.div_mem (F.sub_mem hc hd) (F.mul_mem (F.natCast_mem 2) scale)
  have eq : (c-d)/(2*s)=u-v := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) positive)).mpr
    linear_combination same
  rwa [eq] at h

private theorem level_card (s : Finset ℝ) (x k : ℝ) (all : ∀ a∈s, (a-x)^2=k) :
    s.card≤2 := by
  classical
  by_cases large : 1<s.card
  · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp large
    have sub : s⊆{a,b} := by
      intro c hc
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        third_abscissa ne ((all a ha).trans (all b hb).symm) ((all a ha).trans (all c hc).symm)
    simpa [ne] using Finset.card_le_card sub
  · omega

/-- Two horizontal sets with every cross pair at one squared distance contribute
at most two unordered pairs in total. The ordered product takes the endpoint in the first set first. -/
theorem cross_count (s t : Finset ℝ) (k : ℝ) (all : ∀ a∈s, ∀ b∈t, (a-b)^2=k) :
    s.card*t.card≤2 := by
  classical
  obtain es|⟨x,hx⟩ := s.eq_empty_or_nonempty
  · simp [es]
  obtain et|⟨y,hy⟩ := t.eq_empty_or_nonempty
  · simp [et]
  have capS := level_card s y k (fun a ha => all a ha y hy)
  have capT := level_card t x k (fun b hb => by simpa [sq_sub_comm] using all x hx b hb)
  by_cases large : 1<s.card
  · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp large
    have small : t.card≤1 := Finset.card_le_one.mpr (fun p hp q hq =>
      opposite_abscissas ne
        (by simpa only [sq_sub_comm p a,sq_sub_comm p b] using (all a ha p hp).trans (all b hb p hp).symm)
        (by simpa only [sq_sub_comm q a,sq_sub_comm q b] using (all a ha q hq).trans (all b hb q hq).symm))
    simpa using Nat.mul_le_mul capS small
  · have small : s.card≤1 := by omega
    simpa using Nat.mul_le_mul small capT

end Erdos132.SingletonDistanceField
#print axioms Erdos132.SingletonDistanceField.three_heights
#print axioms Erdos132.SingletonDistanceField.common_product
#print axioms Erdos132.SingletonDistanceField.cross_count
