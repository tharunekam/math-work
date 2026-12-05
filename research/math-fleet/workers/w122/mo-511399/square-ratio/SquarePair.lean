/-! Positive inputs on two factors whose coefficients have square ratio. -/
namespace SixInputs.SquarePair

/-- Two integral factors of the same fixed number for every possible input. -/
theorem norm_identity (p q g x y : Int)
    (H : (g*p^2*x+1)*(g*q^2*x+1)=y^2) :
    (2*p^2*q^2*g*x+p^2+q^2-2*p*q*y) *
    (2*p^2*q^2*g*x+p^2+q^2+2*p*q*y) = (q^2-p^2)^2 := by
  have H' := congrArg (fun z : Int => 4*p^2*q^2*z) H
  grind

/-- Positivity turns the norm identity into an unconditional, finite input bound. -/
theorem input_bound (p q g x y : Int) (hp : 0 < p) (hpq : p < q)
    (hg : 0 < g) (hx : 0 < x) (hy : 0 ≤ y)
    (H : (g*p^2*x+1)*(g*q^2*x+1)=y^2) :
    4*p^2*q^2*g*x + 2*(p^2+q^2) ≤ (q^2-p^2)^2+1 := by
  let u := 2*p^2*q^2*g*x+p^2+q^2-2*p*q*y
  let v := 2*p^2*q^2*g*x+p^2+q^2+2*p*q*y
  have norm : u*v=(q^2-p^2)^2 := norm_identity p q g x y H
  have hq : 0 < q := by omega
  have pp : 0 < p^2 := by have := Int.mul_pos hp hp; grind
  have qq : 0 < q^2 := by have := Int.mul_pos hq hq; grind
  have pq : 0 < p*q := Int.mul_pos hp hq
  have gtimes : 0 < (p^2*q^2)*(g*x) := Int.mul_pos (Int.mul_pos pp qq) (Int.mul_pos hg hx)
  have ytimes := Int.mul_nonneg (Int.le_of_lt pq) hy
  have hv : 0 < v := by dsimp [v]; grind
  have dpos : 0 < q^2-p^2 := by
    have := Int.mul_pos (show 0 < q-p by omega) (show 0 < q+p by omega)
    grind
  have normpos : 0 < (q^2-p^2)^2 := by have := Int.mul_pos dpos dpos; grind
  have hu : 0 < u := by
    by_cases h : 0 < u
    · exact h
    · have := Int.mul_nonpos_of_nonpos_of_nonneg (show u ≤ 0 by omega) (Int.le_of_lt hv)
      omega
  have H1 := Int.mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ v-1 by omega)
  have bound : u+v ≤ u*v+1 := by grind
  rw [norm] at bound
  have sum : u+v=4*p^2*q^2*g*x+2*(p^2+q^2) := by dsimp [u,v]; grind
  omega

#print axioms norm_identity
#print axioms input_bound
end SixInputs.SquarePair
