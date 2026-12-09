import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

open scoped Matrix

namespace BealCM

private theorem pow_one_add_square_zero {R : Type*} [Ring R] (B : R) (hz : B*B=0) :
    ∀ k : ℕ, (1+B)^k = 1+k • B := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ,ih,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,hz,smul_zero,add_zero,
      succ_nsmul]
    abel

/-- A nonidentity determinant-one finite-order action on a plane has no
fixed vector whenever its order is invertible in the coefficient field. -/
theorem plane_torsion_fixed_vector {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (m : ℕ) (hm : (m:K)≠0) (hp : A^m=1) (hd : A.det=1)
    (v : Fin 2 → K) (hv : A *ᵥ v=v) (hv₀ : v≠0) : A=1 := by
  let B := A-1
  have hde : B.det=0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv₀,by simp [B,hv,Matrix.sub_mulVec]⟩
  have hab : 1+B=A := by dsimp [B]; abel
  have hplus : (1+B).det=1 := by rw [hab]; exact hd
  have detB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by simpa [Matrix.det_fin_two] using hde
  have trB : B 0 0+B 1 1=0 := by
    have HE : (1+B 0 0)*(1+B 1 1)-(B 0 1)*(B 1 0)=1 := by
      simpa [Matrix.det_fin_two,Matrix.add_apply,Matrix.one_apply] using hplus
    linear_combination HE-detB
  have hB₂ : B*B=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination B 0 0*trB-detB
    · linear_combination B 0 1*trB
    · linear_combination B 1 0*trB
    · linear_combination B 1 1*trB-detB
  have he : 1+m • B=1 := by rw [←pow_one_add_square_zero B hB₂,hab,hp]
  have hz : m • B=0 := by
    apply add_left_cancel (a := (1:Matrix (Fin 2) (Fin 2) K))
    simpa only [add_zero] using he
  have hzero : B=0 := by
    ext i j
    have h := congrFun (congrFun hz i) j
    change (m • B i j)=0 at h
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hm
  rw [←hab,hzero,add_zero]

/-- Every nontrivial order-five determinant-one element acting on a residual
Frey plane has zero fixed subspace at a registered exponent. -/
theorem registered_wild_plane_no_invariants {p : ℕ} [Fact (Nat.Prime p)] (hp : 113≤p)
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (ha : A≠1) (h5 : A^5=1) (hd : A.det=1) :
    ∀ v : Fin 2 → ZMod p, A *ᵥ v=v → v=0 := by
  intro v hv
  by_contra hn
  have hchar : (5:ZMod p)≠0 := by
    intro hz
    have hle := Nat.le_of_dvd (by decide : 0<5) ((ZMod.natCast_eq_zero_iff 5 p).mp hz)
    omega
  exact ha (plane_torsion_fixed_vector A 5 hchar h5 hd v hv hn)

/-- The residual coefficient field may be the quadratic residue field of an
inert prime of the real-multiplication field. -/
theorem registered_wild_plane_over_residue_field {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (hp : 113≤p) (A : Matrix (Fin 2) (Fin 2) K)
    (ha : A≠1) (h5 : A^5=1) (hd : A.det=1) :
    ∀ v : Fin 2 → K, A *ᵥ v=v → v=0 := by
  intro v hv
  by_contra hn
  have hchar : (5:K)≠0 := by
    intro hz
    have hle := Nat.le_of_dvd (by decide : 0<5) ((CharP.cast_eq_zero_iff K p 5).mp hz)
    omega
  exact ha (plane_torsion_fixed_vector A 5 hchar h5 hd v hv hn)

#print axioms registered_wild_plane_over_residue_field
#print axioms plane_torsion_fixed_vector
#print axioms registered_wild_plane_no_invariants
end BealCM
