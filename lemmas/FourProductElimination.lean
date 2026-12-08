import Init

namespace SquareAdditiveSearch.FourProduct

/-- Clearing a rational square root of an integer introduces no denominator. -/
theorem squareDvdSquare {D X : Int} (h : D^2 ∣ X^2) : D ∣ X := by
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.pow_dvd_pow_iff (by decide : (2:Nat) ≠ 0)).mp
  simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h

/-- Changing the sign of any one input realizes the other signed product. -/
theorem productDifference (u v w z : Int) :
    (2*(u*v+w*z))^2 - (2*(u*z+v*w))^2 =
      4*(u^2-w^2)*(v^2-z^2) := by
  grind

/-- If 2(uv+wz)/D is integral, the other pairing is integral too.
    The two integer factors on the right depend only on the column gaps. -/
theorem integralCompanion {D u v w z N A B : Int} (pos : 0 < D)
    (one : u^2-w^2=D*A) (two : v^2-z^2=D*B)
    (given : 2*(u*v+w*z)=D*N) :
    ∃ M : Int, 2*(u*z+v*w)=D*M ∧ (N-M)*(N+M)=4*A*B := by
  have norm := productDifference u v w z
  rw [given,one,two] at norm
  have eq : (2*(u*z+v*w))^2 = D^2*(N^2-4*A*B) := by
    calc
      _ = (D*N)^2 - 4*(D*A)*(D*B) := by omega
      _ = _ := by grind
  obtain ⟨M,hm⟩ := squareDvdSquare (show D^2 ∣ (2*(u*z+v*w))^2 from ⟨_,eq⟩)
  refine ⟨M,hm,?_⟩
  have h : D^2 * ((N-M)*(N+M)) = D^2 * (4*A*B) := by
    rw [hm] at norm
    grind
  exact Int.eq_of_mul_eq_mul_left (show D^2 ≠ 0 by have hh : 0<D^2 := Int.pow_pos pos; omega) h

/-- The exact polynomial equation in the cleared row parameter T, where
    the actual row offset is T/D. No division, including by N, is needed. -/
theorem offsetEquation {D T a b c d u v w z N : Int}
    (hu : u^2=T+D*a) (hv : v^2=T+D*b) (hw : w^2=T+D*c) (hz : z^2=T+D*d)
    (given : 2*(u*v+w*z)=D*N) :
    ((D*N)^2 + 4*((T+D*a)*(T+D*b)-(T+D*c)*(T+D*d)))^2 =
      16*(D*N)^2*(T+D*a)*(T+D*b) := by
  rw [←hu,←hv,←hw,←hz,←given]
  grind

#print axioms squareDvdSquare
#print axioms integralCompanion
#print axioms offsetEquation

end SquareAdditiveSearch.FourProduct
