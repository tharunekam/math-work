import Init.Data.Int.Lemmas

namespace W122.CongruentGap

/-- Clearing a common positive denominator in a rational right triangle of area k. -/
def Congruent (k : Int) : Prop :=
  ∃ u v w denominator : Int, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < denominator ∧
    u^2 + v^2 = w^2 ∧ u*v = 2*k*denominator^2

private theorem euclid (p q : Int) :
    (p^2-q^2)^2 + (2*p*q)^2 = (p^2+q^2)^2 := by grind

private theorem positiveSquare {t : Int} (ht : 0 < t) : 0 < t^2 := by
  have hp := Int.mul_pos ht ht
  simpa [Int.pow_succ] using hp

/-- A positive point on the plus cubic gives a right triangle of area k. -/
theorem cubic_congruent (k X Y : Int) (hk : 0 < k) (hx : 2*k < X) (hy : 0 < Y)
    (point : Y^2 = X*(X^2+4*k^2)) : Congruent k := by
  let S := X^2-4*k^2
  let P := X^2+4*k^2
  let Q := 4*k*X
  have hx0 : 0 < X := by omega
  have hS : 0 < S := by
    have h := Int.mul_pos (show 0<X-2*k by omega) (show 0<X+2*k by omega)
    have eqn : S=(X-2*k)*(X+2*k) := by unfold S; grind
    omega
  have hP : 0 < P := by
    have h := positiveSquare hx0
    have v := positiveSquare hk
    unfold P
    omega
  have hQ : 0 < Q := Int.mul_pos (show 0<4*k by omega) hx0
  have hU : P^2-Q^2 = S^2 := by unfold S P Q; grind
  have hV : 2*P*Q = 8*k*Y^2 := by rw [point]; unfold P Q; grind
  refine ⟨S^2, 2*P*Q, P^2+Q^2, 2*Y*S, positiveSquare hS, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.mul_pos (by omega) hQ
  · have a := positiveSquare hP
    have b := positiveSquare hQ
    omega
  · exact Int.mul_pos (by omega) hS
  · rw [← hU]
    exact euclid P Q
  · rw [hV]
    grind

/-- The half-difference of any positive symmetric pair is a congruent number. -/
theorem symmetric_gap_is_congruent (A B k Y : Int)
    (ha : 0 < A) (hk : 0 < k) (gap : B=A+2*k) (hy : 0 < Y)
    (square : Y^2=(1+A^2)*(1+A*B)*(1+B^2)) : Congruent k := by
  have hcond : (1+A^2)*(1+A*B)*(1+B^2) =
      (1+A*B)*((1+A*B)^2+4*k^2) := by rw [gap]; grind
  have hpos : 2*k < 1+A*B := by
    have h := Int.mul_nonneg (show 0≤2*k by omega) (show 0≤A-1 by omega)
    have sq := positiveSquare ha
    have eqn : 1+A*B-2*k=A^2+2*k*(A-1)+1 := by rw [gap]; grind
    omega
  exact cubic_congruent k (1+A*B) Y hk hpos hy (square.trans hcond)

#print axioms symmetric_gap_is_congruent
end W122.CongruentGap
