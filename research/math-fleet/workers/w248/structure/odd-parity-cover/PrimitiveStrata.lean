import OddGirthCore

namespace MO515077.OddGirth

/-- The two free integer parameters of the extremal period's centralizer. -/
theorem fixed_iff (x : Mat) : shift x = x ↔ x.b = x.c ∧ x.a = x.d+3*x.b := by
  constructor
  · intro h
    have a := congrArg Mat.a h
    have b := congrArg Mat.b h
    have c := congrArg Mat.c h
    simp only [shift] at a b c
    exact ⟨by omega,by omega⟩
  · rintro ⟨bc,ad⟩
    cases x with
    | mk a b c d =>
      change b = c at bc
      change a = d+3*b at ad
      simp only [shift]
      congr 1 <;> omega

def determinant (x : Mat) : Int := x.a*x.d-x.b*x.c

theorem fixed_determinant (x : Mat) (h : shift x = x) :
    determinant x = (x.d+3*x.b)*x.d-x.b*x.b := by
  have eq := (fixed_iff x).mp h
  unfold determinant
  rw [eq.2,←eq.1]

/-- An explicit integral fixed matrix realizes every represented determinant. -/
theorem of_norm (u v : Int) :
    ∃ x : Mat, shift x = x ∧ determinant x = (u+3*v)*u-v*v :=
  ⟨⟨u+3*v,v,v,u⟩,(fixed_iff _).mpr ⟨rfl,rfl⟩,rfl⟩

#print axioms fixed_iff
#print axioms fixed_determinant
#print axioms of_norm
end MO515077.OddGirth
