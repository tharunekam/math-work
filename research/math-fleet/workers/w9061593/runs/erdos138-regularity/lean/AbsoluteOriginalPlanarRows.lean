import FrozenOriginalPlanarBoxLaws

open Finset E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- With a single transverse coordinate the genuine marked mixed
difference is exactly the original value minus its actual anchor value. -/
theorem original_one_axis_difference {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    (f : (Fin 1 → G) → V) (o x : Fin 1 → G) :
    mixed f o (x-o)=f x-f o := by
  classical
  have all : (univ : Finset (Fin 1))=insert 0 ∅ := by
    ext j
    rw [Subsingleton.elim j 0]
    simp
  have low : corner o (x-o) ∅=o := by funext j; simp [corner]
  have high : corner o (x-o) (insert 0 ∅)=x := by
    funext j
    rw [Subsingleton.elim j 0]
    simp only [corner,mem_insert_self,if_pos,Pi.sub_apply]
    abel
  unfold mixed
  rw [all,split_signed_corner_sum ∅ 0 (notMem_empty _)]
  simpa only [powerset_empty,sum_singleton,card_empty,Nat.sub_zero,pow_zero,one_zsmul,low,high]

/-- A true anchored difference row and its genuine anchor row give one
affine formula for the original F on all its retained heights. Anchor
affinity is measured in the larger parent height index, so it survives
every variable-stride refinement lying inside that parent. -/
theorem absolute_original_planar_row {G Z V : Type*}
    [AddCommGroup G] [AddCommGroup Z] [AddCommGroup V]
    (F : (Fin 1 → G) → Z → V) (o x : Fin 1 → G) (y step : Z)
    (K start d : ℕ) (J : Finset (Fin K)) (B W C U : V)
    (row : ∀ t ∈ J, mixed (fun h => F h (y+t.val • step)) o (x-o)=B+t.val • W)
    (anchor : ∀ t ∈ J, F o (y+t.val • step)=C+(start+t.val*d) • U) :
    ∀ t ∈ J, F x (y+t.val • step)=(B+C+start • U)+t.val • (W+d • U) := by
  intro t ht
  have difference := row t ht
  rw [original_one_axis_difference] at difference
  have val := (sub_eq_iff_eq_add.mp difference).trans
    (congrArg (fun u => (B+t.val • W)+u) (anchor t ht))
  rw [val,add_nsmul,mul_nsmul,nsmul_add]
  abel

end E138Regularity.PhysicalProbeSampling
