module

public import PrimeDimensionProjection

@[expose] public section

namespace Erdos552.PrimeOrder

open scoped BigOperators
open Module LinearMap Matrix

variable {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] [DecidableEq V]

private theorem scaled_idempotent_zero (card : Fintype.card V=p) (M : Matrix V V (ZMod p))
    {c : ZMod p} (nc : c≠0) (mul : M*M=c • M) (tr : M.trace=0)
    {v : V→ZMod p} (nz : v≠0) (kill : M *ᵥ v=0) : M=0 := by
  let L : Matrix V V (ZMod p) ≃ₐ[ZMod p] Module.End (ZMod p) (V→ZMod p) := Matrix.toLinAlgEquiv'
  let D := c⁻¹ • M
  have idD : IsIdempotentElem (L D) := by
    change L D*L D=L D
    rw [←map_mul]
    congr 1
    change (c⁻¹ • M)*(c⁻¹ • M)=_
    rw [smul_mul_assoc,mul_smul_comm,mul,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ nc,mul_one]
  have trD : LinearMap.trace (ZMod p) _ (L D)=0 := by
    change LinearMap.trace _ _ D.toLin'=0
    simp [Matrix.trace_toLin'_eq,D,tr]
  have killed : L D v=0 := by
    change L (c⁻¹ • M) v=0
    rw [map_smul,LinearMap.smul_apply]
    change c⁻¹ • (M *ᵥ v)=0
    simp [kill]
  have eq := projection_zero (by simpa using card) (L D) idD trD nz killed
  have zd : D=0 := L.injective (eq.trans L.map_zero.symm)
  exact (smul_eq_zero.mp zd).resolve_left (inv_ne_zero nc)

/-- Over its prime-order ground field, a centred graph matrix satisfying
a strongly regular adjacency relation collapses unless its linear coefficient vanishes. -/
theorem centered_strong_regular (card : Fintype.card V=p) (U J : Matrix V V (ZMod p))
    (t m : ZMod p) (quad : U^2+t • U=m • J) (ann : U*J=0)
    (tr : (U^2).trace=0) {v : V→ZMod p} (nz : v≠0) (kill : U *ᵥ v=0) :
    t=0 ∨ t • U=m • J := by
  by_cases nt : t=0
  · exact .inl nt
  right
  have cubic : U*(U^2)=(-t) • U^2 := by
    have eq := congrArg (fun B => U*B) quad
    change U*(U^2+t • U)=U*(m • J) at eq
    rw [mul_add,mul_smul_comm,mul_smul_comm,ann,smul_zero,←pow_two] at eq
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left eq
  have quartic : U^2*U^2=(t*t) • U^2 := by
    calc
      U^2*U^2 = U*(U*(U^2)) := by simp only [pow_two,mul_assoc]
      _ = U*((-t) • U^2) := by rw [cubic]
      _ = _ := by rw [mul_smul_comm,cubic,smul_smul,neg_mul_neg]
  have kill' : U^2 *ᵥ v=0 := by rw [pow_two,←Matrix.mulVec_mulVec,kill,Matrix.mulVec_zero]
  have zero := scaled_idempotent_zero card (U^2) (mul_ne_zero nt nt) quartic tr nz kill'
  simpa only [zero,zero_add] using quad

#print axioms centered_strong_regular

end Erdos552.PrimeOrder
