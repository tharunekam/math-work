prelude
import Init

namespace Support26407BCDEBeyondInteger

/-- For an ordinary Euler ratio `A / (A + D)`, the two natural exceptional
factors are equivalent to an exact factorization with two prescribed residues. -/
theorem factorization {A D u v : Nat} (hd : 0 < D) (hu : A ≤ D*u) (hv : A ≤ D*v) :
    D*u*v = A*(u+v+1) ↔ (D*u-A)*(D*v-A) = A*(A+D) := by
  have xu := Nat.sub_add_cancel hu
  have xv := Nat.sub_add_cancel hv
  generalize hx : D*u-A = x at *
  generalize hy : D*v-A = y at *
  have eqx : x + A = D*u := by omega
  have eqy : y + A = D*v := by omega
  constructor
  · intro e
    have prod := congrArg (fun n => n*D) e
    grind
  · intro e
    have prod : D*(D*u*v) = D*(A*(u+v+1)) := by grind
    exact Nat.eq_of_mul_eq_mul_left hd prod

/-- Positive integral exceptional values exist exactly when the indicated
integer has complementary factors in the two required residue classes. -/
theorem integral_solutions {A D : Nat} (ha : 0 < A) (hd : 0 < D) :
    (∃ u v : Nat, 0 < u ∧ 0 < v ∧ D*u*v = A*(u+v+1)) ↔
      ∃ x y : Nat, 0 < x ∧ 0 < y ∧ x*y = A*(A+D) ∧ D ∣ x+A ∧ D ∣ y+A := by
  constructor
  · rintro ⟨u,v,hu,hv,eq⟩
    have lu : A < D*u := Nat.lt_of_mul_lt_mul_right (a := v) (by
      rw [eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) ha)
    have lv : A < D*v := Nat.lt_of_mul_lt_mul_right (a := u) (by
      calc
        A*u < A*(u+v+1) := Nat.mul_lt_mul_of_pos_left (by omega) ha
        _ = D*u*v := eq.symm
        _ = D*v*u := by ac_rfl)
    refine ⟨D*u-A,D*v-A,by omega,by omega,(factorization hd (Nat.le_of_lt lu) (Nat.le_of_lt lv)).mp eq,?_,?_⟩
    · exact ⟨u,Nat.sub_add_cancel (Nat.le_of_lt lu)⟩
    · exact ⟨v,Nat.sub_add_cancel (Nat.le_of_lt lv)⟩
  · rintro ⟨x,y,hx,hy,eq,⟨u,eu⟩,⟨v,ev⟩⟩
    have hu : 0 < u := by
      by_cases zero : u = 0
      · simp [zero] at eu
        omega
      · omega
    have hv : 0 < v := by
      by_cases zero : v = 0
      · simp [zero] at ev
        omega
      · omega
    have gapu : A ≤ D*u := by omega
    have gapv : A ≤ D*v := by omega
    refine ⟨u,v,hu,hv,(factorization hd gapu gapv).mpr ?_⟩
    rw [← eu,← ev,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact eq

#print axioms factorization
#print axioms integral_solutions
end Support26407BCDEBeyondInteger
