import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace Erdos77RowBalls

variable {V P I : Type*} [DecidableEq P]

/-- Ordered pairs of selected rows with the same projection. -/
def projectedCollisions (S : Finset V) (key : V → P) : ℕ :=
  ∑u∈S,(S.filter (fun v => key v=key u)).card

/-- Cauchy-Schwarz applied to the true projection fibers, with their
squared sizes expressed as the number of ordered colliding pairs. -/
theorem fiber_collision_cauchy (S : Finset V) (key : V → P) :
    S.card^2≤(S.image key).card*projectedCollisions S key := by
  classical
  let F:=S.image key
  let cnt:=fun p : P => (S.filter (fun v => key v=p)).card
  have inside (u : V) (hu : u∈S) : key u∈F:=Finset.mem_image_of_mem key hu
  have num : S.card=∑p∈F,cnt p:=Finset.card_eq_sum_card_fiberwise (f:=key) inside
  have sq : (∑p∈F,(cnt p)^2)=projectedCollisions S key := calc
    _ = ∑p∈F,∑_u∈S.filter (fun u => key u=p),cnt p := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,pow_two,cnt]
    _ = _ := Finset.sum_fiberwise_of_maps_to' inside cnt
  have h:=Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℕ)) cnt
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,
    ←num,sq] using h

/-- If the collision budget is too small for even one missing pattern in
every sample, some single sample realizes every possible pattern. -/
theorem exists_full_projection [Fintype P] (S : Finset V) (samples : Finset I)
    (key : I → V → P)
    (room : (Fintype.card P-1)*(∑i∈samples,projectedCollisions S (key i))<
      samples.card*S.card^2) : ∃i∈samples,S.image (key i)=Finset.univ := by
  classical
  by_contra! absent
  have cap (i : I) (hi : i∈samples) : (S.image (key i)).card≤Fintype.card P-1 := by
    have strict : (S.image (key i)).card<(Finset.univ : Finset P).card := by
      by_contra! could
      exact absent i hi (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) could)
    rw [Finset.card_univ] at strict
    omega
  have each (i : I) (hi : i∈samples) :
      S.card^2≤(Fintype.card P-1)*projectedCollisions S (key i) :=
    (fiber_collision_cauchy S (key i)).trans (Nat.mul_le_mul_right _ (cap i hi))
  have total:=Finset.sum_le_sum each
  rw [←Finset.mul_sum] at total
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at total
  exact (Nat.not_lt_of_ge total) room

end Erdos77RowBalls

#print axioms Erdos77RowBalls.fiber_collision_cauchy
#print axioms Erdos77RowBalls.exists_full_projection
