module

public import PrimeDimensionProjection

@[expose] public section

namespace Erdos552.PrimeOrder

open Module LinearMap Matrix

/-- In prime dimension p, a traceless matrix with row eigenvalue k
is recovered modulo p from its square if the square's p-th power is scalar. -/
theorem matrix_prime_power_scalar {p : ℕ} [Fact p.Prime] {n : Type*} [Fintype n] [DecidableEq n]
    (card : Fintype.card n=p) (odd : p≠2) (A : Matrix n n (ZMod p)) (k : ZMod p) (hk : k≠0) (trace : A.trace=0)
    (scalar : (A^2)^p=(k*k) • (1 : Matrix n n (ZMod p)))
    {v : n→ZMod p} (nonzero : v≠0) (eigen : A *ᵥ v=k • v) :
    A^p=k • (1 : Matrix n n (ZMod p)) := by
  classical
  let L : Matrix n n (ZMod p) ≃ₐ[ZMod p] Module.End (ZMod p) (n→ZMod p) :=
    Matrix.toLinAlgEquiv'
  let W := k⁻¹ • A^p
  have power : A^p*A^p=(A^2)^p := by rw [←pow_add,←pow_mul]; congr 1; omega
  have inv : W*W=1 := by
    change (k⁻¹ • A^p)*(k⁻¹ • A^p)=_
    rw [smul_mul_assoc,mul_smul_comm,power,scalar,smul_smul,smul_smul]
    have eq : k⁻¹*(k⁻¹*(k*k))=1 := by
      calc _=(k⁻¹*k)*(k⁻¹*k) := by ac_rfl
           _=1 := by simp [hk]
    simp [eq,mul_assoc]
  have lif : L W*L W=1 := by rw [←map_mul,inv,map_one]
  have ltr : LinearMap.trace (ZMod p) _ (L W)=0 := by
    change LinearMap.trace _ _ W.toLin'=0
    rw [Matrix.trace_toLin'_eq]
    simp [W,Matrix.trace_smul,ZMod.trace_pow_card,trace,(Fact.out : p.Prime).ne_zero]
  have powers (j : ℕ) : L (A^j) v=k^j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',map_mul,Module.End.mul_apply,ih,map_smul]
      change k^j • (A *ᵥ v)=_
      rw [eigen,smul_smul,pow_succ]
  have fixed : L W v=v := by
    change L (k⁻¹ • A^p) v=v
    rw [map_smul,LinearMap.smul_apply,powers,smul_smul,show k^p=k from (by simpa only [ZMod.card] using FiniteField.pow_card k)]
    simp [hk]
  have two : (2:ZMod p)≠0 := by
    intro hz
    have divisor := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact odd (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two |>.mp divisor)
  have half : (2:ZMod p)⁻¹+(2:ZMod p)⁻¹=1 := by
    rw [←two_mul,mul_inv_cancel₀ two]
  have unit := involution_one (by simpa using card) (L W) lif ltr (2:ZMod p)⁻¹ half nonzero fixed
  have w : W=1 := L.injective (unit.trans L.map_one.symm)
  have scaled := congrArg (fun B : Matrix n n (ZMod p) => k • B) w
  simpa [W,smul_smul,hk] using scaled

#print axioms matrix_prime_power_scalar

end Erdos552.PrimeOrder
