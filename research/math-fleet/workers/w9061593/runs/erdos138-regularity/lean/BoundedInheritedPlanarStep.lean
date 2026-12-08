import NestedOriginalPhysicalStep

namespace E138Regularity.PhysicalProbeSampling

/-- Two bounded refinements inside a partition with absorbed terminal
tails preserve the next registered drift. The factor of two accounts for
the whole selected width, including the last ordinary cell. -/
theorem bounded_inherited_planar_step {p H A B M J w r : ℕ} [NeZero p]
    (q : ZMod p) (qn : q≠0) (rp : 0<r) (wp : 0<w)
    (stepCap : r≤A*B) (inner : A*J≤M) (outer : B*M≤H) (tail : w<2*J)
    (old : 96*(q.val*H)≤p) :
    let next := q*(r:ZMod p)
    next≠0 ∧ next.val=q.val*r ∧ 48*(next.val*w)≤p := by
  have total : (A*B)*J≤H := by
    have h := (Nat.mul_le_mul_left B inner).trans outer
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have span : r*w≤2*H := by
    calc
      _ ≤ (A*B)*(2*J) := Nat.mul_le_mul stepCap tail.le
      _ = 2*((A*B)*J) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 total
  have compatible : 48*(q.val*(2*H))≤p := by
    calc
      _ = 96*(q.val*H) := by ring
      _ ≤ _ := old
  exact E138Regularity.Higher.nested_original_physical_step (C:=48) q qn (by decide) rp wp span compatible

end E138Regularity.PhysicalProbeSampling
