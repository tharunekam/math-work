import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- For a discrete law, two independent samples collide no more often than
the probability of hitting its largest atom. -/
theorem collision_le_largest_atom {I:Type*} [Fintype I] [Nonempty I] (w:I→ℝ)
    (nw:∀ i,0≤w i) (mass:(∑ i,w i)=1) :
    ∃ m, (∑ i,(w i)^2)≤w m := by
  classical
  obtain ⟨m,_,hm⟩:=Finset.exists_max_image (Finset.univ:Finset I) w Finset.univ_nonempty
  refine ⟨m,?_⟩
  calc
    _ ≤ ∑ i,w i*w m := Finset.sum_le_sum (fun i _=>by
      rw [pow_two];exact mul_le_mul_of_nonneg_left (hm i (mem_univ i)) (nw i))
    _ = _ := by rw [←Finset.sum_mul,mass,one_mul]

/-- Independently uniform starts certify exact additivity on any set of
increments for which all four edge tests can jointly succeed. -/
theorem four_good_edges_force_freiman {G H:Type*} [AddCommGroup G] [AddCommGroup H]
    (F g:G→H) (a b c d x:G) (balance:a+b=c+d)
    (ha:F (x+a)-F x=g a) (hb:F (x+a+b)-F (x+a)=g b)
    (hc:F (x+c)-F x=g c) (hd:F (x+c+d)-F (x+c)=g d) :
    g a+g b=g c+g d := by
  have eq:x+a+b=x+c+d:=by simp only [add_assoc,balance]
  rw [←ha,←hb,←hc,←hd,eq]
  abel

/-- Two equal input sums formed from sufficiently many common marks have an
exactly cancelling common output contribution. -/
theorem cancel_common_marked_block {H:Type*} [AddCommGroup H] (a b w fa fb:H)
    (ha:fa=w+a) (hb:fb=w+b) : fb-fa=b-a := by
  rw [ha,hb]
  abel

end E138Regularity.Higher
