import FiveIntegralInertia

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
variable {R : Type*} [CommRing R] (a i : R) (hi : i^2= -1)

private def squareEnd {A : Type*} [CommRing A] (f : A→+*A) := f.comp f
private def cubeEnd {A : Type*} [CommRing A] (f : A→+*A) := (squareEnd f).comp f
private def fourthEnd {A : Type*} [CommRing A] (f : A→+*A) := (squareEnd f).comp (squareEnd f)

theorem binary_wild_fifth : (binaryWild a).comp (fourthEnd (binaryWild a))=RingHom.id _ := by
  apply binary_ext <;> simp [fourthEnd,squareEnd]
  <;> linear_combination (betaB a)*(zetaB_fifth a)

theorem binary_tame_twice_eta :
    binaryTame a i hi (binaryTame a i hi (eta a))= -eta a := by
  obtain ⟨_,_,h⟩ := square_root_cyclotomic_lift (zetaB a) (eta a) (constant a i)
    (zetaB_fifth a) (eta_square a) (constant_neg_one a i hi)
  simp only [binaryTame_eta,map_mul,binaryTame_constant,map_pow,binaryTame_zeta]
  linear_combination (eta a)*h

theorem binary_tame_twice_zeta :
    binaryTame a i hi (binaryTame a i hi (zetaB a))=zetaB a := by
  simp only [binaryTame_zeta,map_pow]
  calc ((zetaB a)^4)^4=((zetaB a)^5)^3*zetaB a := by ring
       _=_ := by simp

theorem binary_tame_fourth : (binaryTame a i hi).comp (cubeEnd (binaryTame a i hi))=RingHom.id _ := by
  apply binary_ext
  · intro x; simp [cubeEnd,squareEnd]
  · change binaryTame a i hi (binaryTame a i hi (binaryTame a i hi (binaryTame a i hi (zetaB a))))=_
    rw [binary_tame_twice_zeta,binary_tame_twice_zeta]; rfl
  · simp [cubeEnd,squareEnd]
  · change binaryTame a i hi (binaryTame a i hi (binaryTame a i hi (binaryTame a i hi (eta a))))=_
    rw [binary_tame_twice_eta,map_neg,map_neg,binary_tame_twice_eta,neg_neg]; rfl

/-- This is the full dihedral reversal on the three-stage integral ring. -/
theorem binary_reversal :
    (binaryWild a).comp ((binaryTame a i hi).comp (binaryWild a))=binaryTame a i hi := by
  apply binary_ext <;> simp
  <;> linear_combination (betaB a)*(zetaB_fifth a)

/-- The two explicit substitutions are actual ring automorphisms. -/
def wildAutomorphism : BinaryRing a≃+*BinaryRing a :=
  RingEquiv.ofRingHom (binaryWild a) (fourthEnd (binaryWild a)) (binary_wild_fifth a) (by
    ext x : 1
    exact DFunLike.congr_fun (binary_wild_fifth a) x)

def tameAutomorphism : BinaryRing a≃+*BinaryRing a :=
  RingEquiv.ofRingHom (binaryTame a i hi) (cubeEnd (binaryTame a i hi)) (binary_tame_fourth a i hi) (by
    ext x : 1
    exact DFunLike.congr_fun (binary_tame_fourth a i hi) x)

#print axioms binary_wild_fifth
#print axioms binary_tame_fourth
#print axioms binary_reversal
#print axioms wildAutomorphism
#print axioms tameAutomorphism
end
end BealCM.FiveFibre.IntegralTower
