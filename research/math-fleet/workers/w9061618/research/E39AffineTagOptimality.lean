import E39ThreeStrideTags

namespace DenseSidon.MixedRadix.IndexTwelveTags

/-- Mixed sums of two increasing affine encodings determine their ordered
arguments. Translating either encoding leaves this property unchanged. -/
def directSlopes (M u v : ℕ) : Prop :=
  ∀ a b c d : ℕ, a<M → b<M → c<M → d<M → u*a+v*b=u*c+v*d → a=c ∧ b=d

/-- If both steps are small, the exchanged steps (v,0) and (0,u)
give the same mixed sum. -/
theorem second_step_large {M u v : ℕ} (up : 0<u) (order : u≤v)
    (recover : directSlopes M u v) : M≤v := by
  by_contra! small
  have a := recover v 0 0 u small (by omega) (by omega) (by omega) (by ring)
  omega

/-- Equal steps have the immediate collision (1,0) versus (0,1). -/
theorem distinct_steps {M u v : ℕ} (hm : 2≤M) (recover : directSlopes M u v) : u≠v := by
  rintro rfl
  have e := recover 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by ring)
  omega

/-- The earlier 2M²−1 radix is exactly optimal within all three affine
integer progressions with nonnegative increasing positions and a common
carry-free radix. All three class-pair sums have to decode. -/
theorem affine_optimal {M u v w R : ℕ} (hm : 2≤M) (up : 0<u) (uv : u≤v) (vw : v≤w)
    (first : directSlopes M u v) (last : directSlopes M v w)
    (carry : 2*(w*(M-1))<R) : shortRadix M≤R := by
  have middle := second_step_large up uv first
  have diff := distinct_steps hm last
  have hi : M+1≤w := by omega
  have spread := Nat.mul_le_mul_right (M-1) hi
  unfold shortRadix
  omega

end DenseSidon.MixedRadix.IndexTwelveTags
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.second_step_large
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.distinct_steps
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.affine_optimal
