import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.NormNum

/-! The last linear-algebra implication of the coefficient-two principal
divisor calculation. The two concrete determinants are separately
calculated from the 570-by-589 integer valuation matrix in PARI. -/
namespace JSP000550.PrincipalMinorIndex

/-- A square matrix whose image is in U puts det(A) times every vector in U. -/
theorem det_smul_mem {n : Type*} [Fintype n] [DecidableEq n]
    (U : Submodule ℤ (n → ℤ)) (A : Matrix n n ℤ)
    (hA : ∀ z, A.mulVec z ∈ U) (x : n → ℤ) : A.det • x ∈ U := by
  have h := hA (A.adjugate.mulVec x)
  rwa [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h

/-- Two integer maximal minors with a Bezout relation span the full target. -/
theorem top_of_two_minors {n : Type*} [Fintype n] [DecidableEq n]
    (U : Submodule ℤ (n → ℤ)) (A B : Matrix n n ℤ) (u v : ℤ)
    (hA : ∀ z, A.mulVec z ∈ U) (hB : ∀ z, B.mulVec z ∈ U)
    (h : u * A.det + v * B.det = 1) : U = ⊤ := by
  apply le_antisymm le_top
  intro x _
  have hx := U.add_mem (U.smul_mem u (det_smul_mem U A hA x))
    (U.smul_mem v (det_smul_mem U B hB x))
  rwa [← mul_smul, ← mul_smul, ← add_smul, h, one_smul] at hx

/-- Exact integer Bezout identity for the absolute values of the two
separately checked arithmetic minors. Signs may be absorbed into u and v. -/
theorem displayed_minor_bezout :
  (127714983183845942159002548039282418433477303997150447 : ℤ) * 1502262428172197478302795692045201435428046989783099 +
    (-722195156525873824666760715306347625101100398264926 : ℤ) * 265664230808036475336450102681316403898105496667082902 = 1 := by norm_num

end JSP000550.PrincipalMinorIndex
#print axioms JSP000550.PrincipalMinorIndex.det_smul_mem
#print axioms JSP000550.PrincipalMinorIndex.top_of_two_minors
#print axioms JSP000550.PrincipalMinorIndex.displayed_minor_bezout
