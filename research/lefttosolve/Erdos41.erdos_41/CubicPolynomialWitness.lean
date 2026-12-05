module
prelude
public import CubicPolynomialCollision
public import Init.Data.Int.Order
public import Init.Grind
public import Init.Omega

@[expose] public section
namespace Erdos41.CubicPolynomialCollision

private theorem lower_shape (a S k n : Int) :
    (3*a+2*S+k+2*(S+2)*n+12*a*n^2-6*a-3*S) - (S+2+12*a*n) =
      -3*a-2*S+k-2+2*(S*n)+4*n+12*(a*n)+12*((a*n)*(n-2)) := by
  grind

/-- At every late cutoff two different triples of nonnegative indices yield the
same cubic sum. The first index on the right dominates the entire left triple. -/
theorem late_collision (a b c d N : Int) (ha : 0 < a) :
    ∃ i j l i' j' l' : Int,
      max N 0 ≤ i ∧ max N 0 ≤ j ∧ max N 0 ≤ l ∧
      max N 0 ≤ i' ∧ max N 0 ≤ j' ∧ max N 0 ≤ l' ∧
      i < i' ∧ j < i' ∧ l < i' ∧
      value a b c d i + value a b c d j + value a b c d l =
        value a b c d i' + value a b c d j' + value a b c d l' := by
  let k : Int := if b < 0 then 1-b else b+1
  have hk : 1 ≤ k := by dsimp [k]; split <;> omega
  have hbk : 1 ≤ b+k := by dsimp [k]; split <;> omega
  have hak : 0 ≤ (a-1)*k := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.one_mul] at hak
  let S := b-1+3*a*k
  have hS : 0 < S := by dsimp only [S]; rw [Int.mul_assoc]; omega
  let n := max N 0 + S + a + 5
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hN : max N 0 + S + a ≤ n := by dsimp [n]; omega
  have han : 0 ≤ (a-1)*n := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.one_mul] at han
  have hann : 0 ≤ (a*n)*(n-2) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hSn : 0 ≤ S*n := Int.mul_nonneg (by omega) (by omega)
  let x := S+2+12*a*n
  let w := 3*a+2*S+k+2*(S+2)*n+12*a*n^2
  let u := w-6*a-3*S
  have hx : 6*a+3*S < x := by dsimp only [x]; rw [Int.mul_assoc]; omega
  have hlo : max N 0 ≤ u-x := by dsimp only [u,w,x]; rw [lower_shape]; omega
  have hlast : max N 0 ≤ w-4*S := by dsimp [u] at hlo; omega
  refine ⟨u+x,u-x,w,u+x+2*S,u-x+2*S,w-4*S,?_,hlo,?_,?_,?_,hlast,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · dsimp [u]; omega
  · exact polynomial_identity a b c d k n

end Erdos41.CubicPolynomialCollision
#print axioms Erdos41.CubicPolynomialCollision.late_collision
