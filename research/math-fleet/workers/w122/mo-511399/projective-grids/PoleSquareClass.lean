import Init.Data.Int.Lemmas

namespace W122.PoleSquareClass

/-- A fourth branch factor can be moved against the projective denominator in square classes. -/
theorem markedPairIdentity
    (Y₁ Y₂ Z₁ Z₂ L₁ L₂ D₁ D₂ F₁ F₂ K : Int)
    (old₁ : Y₁^2=F₁*D₁) (old₂ : Y₂^2=F₂*D₂)
    (new₁ : Z₁^2*L₁^3=K*F₁) (new₂ : Z₂^2*L₂^3=K*F₂) :
    (Z₁*L₁*Y₂)^2*(L₁*D₁)=(Z₂*L₂*Y₁)^2*(L₂*D₂) := by
  have left : (Z₁*L₁*Y₂)^2*(L₁*D₁)=(Z₁^2*L₁^3)*Y₂^2*D₁ := by grind
  have right : (Z₂*L₂*Y₁)^2*(L₂*D₂)=(Z₂^2*L₂^3)*Y₁^2*D₂ := by grind
  rw [left,right,new₁,new₂,old₁,old₂]
  grind

#print axioms markedPairIdentity
end W122.PoleSquareClass
