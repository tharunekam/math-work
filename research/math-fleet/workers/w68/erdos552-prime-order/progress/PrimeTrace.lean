import Mathlib
import PrimeOrderRigidity

namespace W68PrimeOrder

open Module LinearMap

/-- In dimension p over the prime field, a zero-trace projection with a
nonzero kernel is zero. This retains the positive-characteristic rank information. -/
theorem traceZeroProjection {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (dim : finrank (ZMod p) V = p) (f : Module.End (ZMod p) V)
    (projection : IsIdempotentElem f) (trace_zero : trace (ZMod p) V f = 0)
    (x : V) (nonzero : x ≠ 0) (killed : f x = 0) : f = 0 := by
  have proper : LinearMap.range f ≠ ⊤ := by
    intro full
    have mem : x ∈ LinearMap.range f := by simp [full]
    have fix := projection.isProj_range.map_id x mem
    exact nonzero (fix.symm.trans killed)
  have small : finrank (ZMod p) (LinearMap.range f) < p := by
    have bound := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    simpa only [finrank_top, dim] using bound
  have cast_zero : (finrank (ZMod p) (LinearMap.range f) : ZMod p) = 0 :=
    projection.isProj_range.trace.symm.trans trace_zero
  have divides := (CharP.cast_eq_zero_iff (ZMod p) p _).mp cast_zero
  have rank_zero : finrank (ZMod p) (LinearMap.range f) = 0 := by
    by_contra hn
    have large := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) divides
    omega
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp rank_zero)

/-- A trace-zero involution in odd prime dimension that fixes a nonzero
vector must be the identity. Its negative projector has zero trace. -/
theorem primeInvolution {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (dim : finrank (ZMod p) V = p) (two : (2 : ZMod p) ≠ 0)
    (S : Module.End (ZMod p) V) (involution : S*S = 1)
    (trace_zero : trace (ZMod p) V S = 0) (x : V) (nonzero : x ≠ 0) (fixed : S x = x) :
    S = 1 := by
  let E : Module.End (ZMod p) V := (2 : ZMod p)⁻¹ • (1 - S)
  have squared : (1-S)*(1-S) = (2 : ZMod p) • (1-S) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, involution, two_smul]
    abel
  have idempotent : IsIdempotentElem E := by
    change ((2 : ZMod p)⁻¹ • (1-S)) * ((2 : ZMod p)⁻¹ • (1-S)) = (2 : ZMod p)⁻¹ • (1-S)
    rw [smul_mul_assoc, mul_smul_comm, squared, smul_smul, smul_smul]
    congr 1
    field_simp
  have tr : trace (ZMod p) V E = 0 := by
    simp [E, LinearMap.trace_one, dim, trace_zero]
  have killed : E x = 0 := by simp [E, fixed]
  have e0 := traceZeroProjection dim E idempotent tr x nonzero killed
  have dif : (1 : Module.End (ZMod p) V) - S = 0 :=
    (smul_eq_zero.mp e0).resolve_left (inv_ne_zero two)
  exact (sub_eq_zero.mp dif).symm

/-- Frobenius preserves the trace over the prime field. Applied to a normalized
adjacency matrix whose square has scalar p-th power, it selects its unique sign. -/
theorem normalizedPrimePower {p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin p) (Fin p) (ZMod p)) (two : (2 : ZMod p) ≠ 0)
    (trace_zero : A.trace = 0) (frobenius : (A^p)^2 = 1)
    (x : Fin p → ZMod p) (nonzero : x ≠ 0) (fixed : A.mulVec x = x) : A^p = 1 := by
  let S : Module.End (ZMod p) (Fin p → ZMod p) := Matrix.toLinAlgEquiv' (A^p)
  have square : S*S = 1 := by
    change Matrix.toLinAlgEquiv' (A^p) * Matrix.toLinAlgEquiv' (A^p) = 1
    rw [← map_mul, ← pow_two, frobenius, map_one]
  have tr : trace (ZMod p) (Fin p → ZMod p) S = 0 := by
    change trace (ZMod p) (Fin p → ZMod p) (Matrix.toLin' (A^p)) = 0
    rw [Matrix.trace_toLin'_eq, ZMod.trace_pow_card, trace_zero]
    exact zero_pow (Fact.out : p.Prime).ne_zero
  have fix_pow (m : ℕ) : (A.toLin' ^ m) x = x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      exact fixed
  have sx : S x = x := by
    change Matrix.toLin' (A^p) x = x
    rw [Matrix.toLin'_pow]
    exact fix_pow p
  have dim : finrank (ZMod p) (Fin p → ZMod p) = p := by simp
  have iden := primeInvolution dim two S square tr x nonzero sx
  have image : Matrix.toLinAlgEquiv' (A^p) =
      Matrix.toLinAlgEquiv' (1 : Matrix (Fin p) (Fin p) (ZMod p)) := by
    simpa only [map_one] using iden
  exact Matrix.toLinAlgEquiv'.injective image

/-- The positive root sign makes the shifted normalized adjacency matrix nilpotent. -/
theorem normalizedNilpotent {p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin p) (Fin p) (ZMod p)) (two : (2 : ZMod p) ≠ 0)
    (trace_zero : A.trace = 0) (frobenius : (A^p)^2 = 1)
    (x : Fin p → ZMod p) (nonzero : x ≠ 0) (fixed : A.mulVec x = x) :
    IsNilpotent (A-1) := by
  have chosen := normalizedPrimePower A two trace_zero frobenius x nonzero fixed
  refine ⟨p, ?_⟩
  rw [sub_pow_char_of_commute p (Commute.one_right A), chosen, one_pow, sub_self]

end W68PrimeOrder
