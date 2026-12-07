import SingletonActualAnchors

namespace Erdos132.SingletonDistanceField

theorem product_mem_iff_square (F : Subfield ℝ) (u v : ℝ) :
    u*v∈F ↔ ∃ t∈F, t^2=u^2*v^2 := by
  constructor
  · intro h
    exact ⟨u*v,h,by ring⟩
  · rintro ⟨t,inside,eq⟩
    have zero : (u*v-t)*(u*v+t)=0 := by linear_combination -eq
    rcases mul_eq_zero.mp zero with h|h
    · rwa [sub_eq_zero.mp h]
    · have e : u*v= -t := by linarith
      rw [e]
      exact F.neg_mem inside

theorem field_test_from_heights (F : Subfield ℝ) {s x y u v : ℝ}
    (scale : s∈F) (nz : s≠0) (hx : x∈F) (hy : y∈F) (hu : u^2∈F) (hv : v^2∈F) :
    chartSq s (x,u) (y,v)∈F ↔ ∃ t∈F, t^2=u^2*v^2 := by
  rw [← product_mem_iff_square]
  have base := F.add_mem (F.add_mem (F.pow_mem (F.sub_mem hx hy) 2) hu) hv
  constructor
  · intro hit
    have inside := F.div_mem (F.sub_mem base (F.div_mem hit scale)) (F.natCast_mem 2)
    have e : (((x-y)^2+u^2+v^2)-chartSq s (x,u) (y,v)/s)/2=u*v := by
      unfold chartSq
      dsimp only
      field_simp [nz] <;> ring
    exact e ▸ inside
  · intro prod
    have inside := F.mul_mem scale (F.sub_mem base (F.mul_mem (F.natCast_mem 2) prod))
    have e : s*((x-y)^2+u^2+v^2-2*(u*v))=chartSq s (x,u) (y,v) := by
      unfold chartSq
      dsimp only
      ring
    exact e ▸ inside

theorem pair_quadratic (s x y u v : ℝ) :
    (chartSq s (x,u) (y,v)-s*((x-y)^2+u^2+v^2))^2=4*s^2*(u^2*v^2) := by
  unfold chartSq
  dsimp only
  ring

end Erdos132.SingletonDistanceField

#print axioms Erdos132.SingletonDistanceField.product_mem_iff_square
#print axioms Erdos132.SingletonDistanceField.field_test_from_heights
#print axioms Erdos132.SingletonDistanceField.pair_quadratic
