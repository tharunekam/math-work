import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

open WeierstrassCurve

namespace BealCM

/-- The supersingular characteristic-three model from the two stable cubic
components, written as the actual mathlib Weierstrass curve Y²=X³-X. -/
def threeSpecialElliptic (K : Type*) [Field K] : WeierstrassCurve K :=
  ⟨0,0,0,-1,0⟩

theorem three_special_discriminant {K : Type*} [Field K] [CharP K 3] :
    (threeSpecialElliptic K).Δ=1 := by
  have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
  calc
    _ = 64 := by norm_num [threeSpecialElliptic,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
                       WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    _ = 1 := by linear_combination 21*h₃

instance (K : Type*) [Field K] [CharP K 3] : (threeSpecialElliptic K).IsElliptic :=
  ⟨by rw [three_special_discriminant]; exact isUnit_one⟩

/-- An automorphism acting with differential scalar whose square is not one
forces j=0 in characteristic three. This follows directly from the
transformation law for b₂; the correction term 12r vanishes here. -/
theorem elliptic_three_j_of_differential {K : Type*} [Field K] [CharP K 3]
    (E : WeierstrassCurve K) [E.IsElliptic] (C : VariableChange K)
    (hC : C • E=E) (hu : (C.u:K)^2≠1) : E.j=0 := by
  have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
  have h₁₂ : (12:K)=0 := by linear_combination 4*h₃
  apply E.j_eq_zero_of_char_three
  by_contra hn
  have ht := congrArg WeierstrassCurve.b₂ hC
  rw [E.variableChange_b₂ C,h₁₂,zero_mul,add_zero] at ht
  have hi : ((↑C.u⁻¹:K)^2)=1 :=
    mul_right_cancel₀ hn (by simpa using ht : (↑C.u⁻¹:K)^2*E.b₂=1*E.b₂)
  rw [Units.val_inv_eq_inv_val,inv_pow,inv_eq_one] at hi
  exact hu hi

/-- Classification of all admissible changes fixing the standard special
elliptic curve in characteristic three. The differential image has fourth
power one and its kernel consists exactly of the three translations. -/
theorem three_special_variable_change_iff {K : Type*} [Field K] [CharP K 3]
    (C : VariableChange K) : C • threeSpecialElliptic K=threeSpecialElliptic K ↔
      C.s=0 ∧ C.t=0 ∧ (C.u:K)^4=1 ∧ C.r^3=C.r := by
  have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
  have h₂ : (2:K)=-1 := by linear_combination h₃
  have hi : (↑C.u⁻¹:K)≠0 := (C.u⁻¹).ne_zero
  constructor
  · intro h
    have h₁ := congrArg WeierstrassCurve.a₁ h
    have h₃' := congrArg WeierstrassCurve.a₃ h
    have h₄ := congrArg WeierstrassCurve.a₄ h
    have h₆ := congrArg WeierstrassCurve.a₆ h
    have hs : C.s=0 := by
      simpa [WeierstrassCurve.variableChange_a₁,threeSpecialElliptic,h₂,hi] using h₁
    have ht : C.t=0 := by
      simpa [WeierstrassCurve.variableChange_a₃,threeSpecialElliptic,h₂,hi] using h₃'
    have huinv : (↑C.u⁻¹:K)^4=1 := by
      simpa [WeierstrassCurve.variableChange_a₄,threeSpecialElliptic,hs,ht,h₃] using h₄
    have hu : (C.u:K)^4=1 := by
      rwa [Units.val_inv_eq_inv_val,inv_pow,inv_eq_one] at huinv
    have hr : -C.r+C.r^3=0 := by
      simpa [WeierstrassCurve.variableChange_a₆,threeSpecialElliptic,hs,ht,hi] using h₆
    exact ⟨hs,ht,hu,by linear_combination hr⟩
  · rintro ⟨hs,ht,hu,hr⟩
    have huinv : (↑C.u⁻¹:K)^4=1 := by rw [Units.val_inv_eq_inv_val,inv_pow,hu,inv_one]
    ext <;> simp [WeierstrassCurve.variableChange_def,threeSpecialElliptic,hs,ht,h₃,huinv,hr]

/-- The three characteristic-three translations are rational over the prime
field, in every residue field, independent of its size. -/
theorem three_translation_iff {K : Type*} [Field K] [CharP K 3] (r : K) :
    r^3=r ↔ r=0 ∨ r=1 ∨ r=-1 := by
  constructor
  · intro h
    have hz : r*(r-1)*(r+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp hz with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · right; right; linear_combination h
  · rintro (rfl|rfl|rfl) <;> norm_num

/-- Genuine Weierstrass coordinate changes realizing translations and
fourth-root scalings. -/
def threeSpecialChange {K : Type*} [Field K] (u : Kˣ) (r : K) : VariableChange K :=
  ⟨u,r,0,0⟩

theorem three_special_composition {K : Type*} [Field K] (u v : Kˣ) (r s : K) :
    threeSpecialChange u r * threeSpecialChange v s =
      threeSpecialChange (u*v) (r*(v:K)^2+s) := by
  ext <;> simp [threeSpecialChange,VariableChange.mul_def]

/-- Conjugation by a fourth root with square minus one inverts all three
translations. The square of this order-four change is the elliptic negation.
These are the dicyclic relations on the actual curve. -/
theorem three_special_dicyclic_relations {K : Type*} [Field K] [CharP K 3]
    (u : Kˣ) (hu : (u:K)^2=-1) :
    threeSpecialChange u 0 ^ 2=threeSpecialChange (-1) 0 ∧
    threeSpecialChange 1 1 ^ 3=(1:VariableChange K) ∧
    threeSpecialChange 1 1 * threeSpecialChange u 0 =
      threeSpecialChange u 0 * threeSpecialChange 1 (-1) := by
  have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
  have hu' : u*u=-1 := Units.ext (by simpa [pow_two] using hu)
  constructor
  · simp [pow_two,three_special_composition,hu']
  constructor
  · rw [pow_succ,pow_two,three_special_composition,three_special_composition]
    ext <;> simp [threeSpecialChange,VariableChange.one_def] <;> linear_combination h₃
  · simp [three_special_composition,hu]

#print axioms three_special_discriminant
#print axioms elliptic_three_j_of_differential
#print axioms three_special_variable_change_iff
#print axioms three_translation_iff
#print axioms three_special_dicyclic_relations
end BealCM
