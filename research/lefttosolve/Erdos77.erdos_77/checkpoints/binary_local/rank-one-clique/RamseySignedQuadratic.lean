prelude
import RamseyTripleEnergy
import Init.Data.Int.Pow
import Init.Grind

namespace Erdos77SignedApproximation

open Erdos77TripleEnergy

/-- An orthogonal-column square table can have a common squared column norm
different from its order. This formulation covers integer conference matrices. -/
theorem weighted_energy (n : Nat) (w : Int) (a : Nat → Nat → Int) (v : Nat → Int)
    (orth : ∀ x, x<n → ∀ y, y<n →
      total n (fun k => a k x*a k y) = if x=y then w else 0) :
    total n (fun i => correlation n a v i * correlation n a v i) =
      w * total n (fun i => v i*v i) := by
  calc
    _ = total n (fun k => total n (fun x => total n (fun y =>
        (a k x * v x) * (a k y * v y)))) := by
      apply total_congr
      intro k _; exact product_totals n _
    _ = total n (fun x => total n (fun y => total n (fun k =>
        (a k x * v x) * (a k y * v y)))) := by
      rw [total_comm n n (fun k x => total n (fun y => (a k x * v x) * (a k y * v y)))]
      apply total_congr
      intro x _; exact total_comm n n _
    _ = total n (fun x => total n (fun y => if x=y then w*(v x*v x) else 0)) := by
      apply total_congr
      intro x hx
      apply total_congr
      intro y hy
      calc
        _ = total n (fun k => (v x*v y)*(a k x*a k y)) := by
          apply total_congr
          intro k _
          simp only [Int.mul_left_comm,Int.mul_comm]
        _ = (v x*v y)*(if x=y then w else 0) := by rw [total_scale,orth x hx y hy]
        _ = _ := by
          by_cases h : x=y
          · subst y; simp [Int.mul_comm]
          · simp [h]
    _ = _ := by
      rw [← total_scale]
      apply total_congr
      intro x hx
      rw [total_single,if_pos hx]

private theorem sum_squares_nonneg (n : Nat) (f : Nat → Int) :
    0 ≤ total n (fun i => f i*f i) := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have h := Int.sq_nonneg (f n)
    have sq : f n ^ 2 = f n * f n := by grind
    rw [sq] at h
    exact Int.add_nonneg ih h

/-- Integer test of the Rayleigh quotient, obtained by expanding
the squared norm of the correlation vector minus a scalar multiple of the input. -/
theorem signed_quadratic_bound (n : Nat) (w t : Int) (a : Nat → Nat → Int) (v : Nat → Int)
    (orth : ∀ x, x<n → ∀ y, y<n →
      total n (fun k => a k x*a k y) = if x=y then w else 0) :
    (2*t) * total n (fun i => v i * correlation n a v i)
      ≤ (w+t*t) * total n (fun i => v i*v i) := by
  let b := correlation n a v
  have nn := sum_squares_nonneg n (fun i => b i-t*v i)
  have eq : total n (fun i => (b i-t*v i)*(b i-t*v i)) =
      total n (fun i => b i*b i) + (t*t)*total n (fun i => v i*v i)
        + (-(2*t))*total n (fun i => v i*b i) := by
    rw [← total_scale,← total_scale,← total_add,← total_add]
    apply total_congr
    intro i _; grind
  change 0 ≤ total n (fun i => (b i-t*v i)*(b i-t*v i)) at nn
  rw [eq] at nn
  have en := weighted_energy n w a v orth
  change total n (fun i => b i*b i)=_ at en
  rw [en,Int.neg_mul] at nn
  change (2*t)*total n (fun i => v i*b i) ≤ _
  rw [Int.add_mul]
  omega

end Erdos77SignedApproximation

#print axioms Erdos77SignedApproximation.weighted_energy
#print axioms Erdos77SignedApproximation.signed_quadratic_bound
