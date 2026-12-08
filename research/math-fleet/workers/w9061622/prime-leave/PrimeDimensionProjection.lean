module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Erdos552.PrimeOrder

open Module LinearMap

/-- In dimension p over the field of p elements, an idempotent with trace
zero and a nonzero kernel vector is zero. -/
theorem projection_zero {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (dim : finrank (ZMod p) V=p) (D : V →ₗ[ZMod p] V) (idem : IsIdempotentElem D)
    (trace : LinearMap.trace (ZMod p) V D=0) {v : V} (nonzero : v≠0) (killed : D v=0) :
    D=0 := by
  have proper : D.range ≠ ⊤ := by
    intro full
    have mem : v∈D.range := by simp [full]
    exact nonzero (((idem.mem_range_iff.mp mem).symm).trans killed)
  have bound : finrank (ZMod p) D.range<p := by
    exact lt_of_lt_of_eq (Submodule.finrank_lt proper) dim
  rw [idem.isProj_range.trace] at trace
  have divides : p∣finrank (ZMod p) D.range := (ZMod.natCast_eq_zero_iff ..).mp trace
  have vanishes : finrank (ZMod p) D.range=0 := by
    by_contra h
    exact (Nat.not_le_of_gt bound) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) divides)
  rw [finrank_eq_zero_iff_of_free,Submodule.subsingleton_iff_eq_bot,LinearMap.range_eq_bot] at vanishes
  exact vanishes

/-- An involution on a prime-dimensional space of the same odd
characteristic is the identity if it has trace zero and a nonzero fixed vector. -/
theorem involution_one {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (dim : finrank (ZMod p) V=p) (U : V →ₗ[ZMod p] V)
    (involution : U*U=1) (trace : LinearMap.trace (ZMod p) V U=0)
    (half : ZMod p) (twice : half+half=1) {v : V} (nonzero : v≠0) (fixed : U v=v) : U=1 := by
  let D : V →ₗ[ZMod p] V := half • (1-U)
  have evaluate (x : V) : D x=half • (x-U x) := rfl
  have uu (x : V) : U (U x)=x := DFunLike.congr_fun involution x
  have negate (x : V) : U (D x)= -(D x) := by
    rw [evaluate,map_smul,map_sub,uu,←smul_neg,neg_sub]
  have idem : IsIdempotentElem D := by
    ext x
    change D (D x)=D x
    rw [evaluate (D x),negate,sub_neg_eq_add,smul_add,←add_smul,twice,one_smul]
  have trD : LinearMap.trace (ZMod p) V D=0 := by
    simp [D,map_sub,LinearMap.trace_one,dim,trace]
  have killed : D v=0 := by rw [evaluate,fixed,sub_self,smul_zero]
  have zero := projection_zero dim D idem trD nonzero killed
  have hn : half≠0 := by intro h; simp [h] at twice
  ext x
  have annihilates : half • (x-U x)=0 := (evaluate x).symm.trans (DFunLike.congr_fun zero x)
  exact (sub_eq_zero.mp ((smul_eq_zero.mp annihilates).resolve_left hn)).symm

#print axioms involution_one
#print axioms projection_zero

end Erdos552.PrimeOrder
