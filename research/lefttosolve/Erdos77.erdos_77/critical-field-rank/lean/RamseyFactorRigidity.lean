module
prelude
public import RamseyGaussianPivots
public import RamseyMatrixPivotCapacity

@[expose] public section

namespace Erdos77FactorRigidity

open Lean.Grind Erdos77Universality Erdos77GaussianPivots

/-- An ordinary rank-at-most-r factorization: one row vector and one
column vector of length r at each vertex. -/
def FactorRankAtMost {V K : Type} [Field K] (r : Nat) (M : V → V → K) : Prop :=
  ∃ F G : V → Vec K r, ∀ x y, M x y=dot r (F x) (G y)

/-- Over any commutative field, a graph with no homogeneous set larger
than k can agree with an arbitrary rank-r matrix on at most r+k*2^r
vertices, ignoring all diagonal entries. -/
theorem exact_order {V K : Type} [Field K] (R : V → V → Bool) (sym : ∀ x y,R x y=R y x)
    (M : V → V → K) (r k : Nat) (rank : FactorRankAtMost r M) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c T, Mono R c S T → T.length≤k)
    (fit : ∀ x∈S, ∀ y∈S, x≠y → M x y=if R x y then 1 else 0) :
    S.length≤r+k*2^r := by
  obtain ⟨F,G,factor⟩ := rank
  obtain ⟨P,ps,dim,recov⟩ := determining_coordinates r G S
  have bound : S.length≤P.length+k*2^P.length := by
    apply determining_pivots_bound sym S P k uniq cap
    intro x hx xp y hy yp agree z hz zx zy
    have probes (p) (hp : p∈P) : dot r (F x) (G p)=dot r (F y) (G p) := by
      rw [← factor,← factor]
      have xn : x≠p := fun e => xp (e ▸ hp)
      have yn : y≠p := fun e => yp (e ▸ hp)
      rw [fit x hx p (ps hp) xn,fit y hy p (ps hp) yn,agree p hp]
    have e := recov (F x) (F y) probes z hz
    rw [←factor,←factor,fit x hx z hz (Ne.symm zx),fit y hy z hz (Ne.symm zy)] at e
    cases h : R x z <;> cases j : R y z <;> simp only [h,j,Bool.false_eq_true,if_false,if_true] at e ⊢
    · exact False.elim (Field.zero_ne_one e)
    · exact False.elim (Field.zero_ne_one e.symm)
  exact Nat.le_trans bound (Nat.add_le_add dim (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) dim)))

theorem first_moment_rank {V K : Type} [Field K] (R : V → V → Bool) (sym : ∀ x y,R x y=R y x)
    (M : V → V → K) (r k : Nat) (rank : FactorRankAtMost r M) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c T, Mono R c S T → T.length≤k)
    (fit : ∀ x∈S, ∀ y∈S, x≠y → M x y=if R x y then 1 else 0)
    (kp : 0<k) (order : 2^((k-2)/2)≤S.length) :
    (k-2)/2 ≤ r+(k.log2+1) :=
  Erdos77MatrixPivots.first_moment_rank_lower S.length r k kp order (exact_order R sym M r k rank S uniq cap fit)

end Erdos77FactorRigidity

#print axioms Erdos77FactorRigidity.exact_order
#print axioms Erdos77FactorRigidity.first_moment_rank
