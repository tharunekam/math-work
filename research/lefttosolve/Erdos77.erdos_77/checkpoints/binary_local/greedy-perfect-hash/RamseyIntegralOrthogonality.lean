prelude
import Init.Data.AC
import RamseyTripleEnergy

namespace Erdos77IntegralPacking

open Erdos77TripleEnergy

/-- A finite sum with its square-positivity rule. This interface also applies
to nested finite sums on product coordinate spaces. -/
structure QuadSum (ι : Type) where
  val : (ι → Int) → Int
  add : ∀ f g, val (fun x => f x + g x) = val f + val g
  scale : ∀ (c : Int) f, val (fun x => c*f x) = c*val f
  sq : ∀ f : ι → Int, 0 ≤ val (fun x => f x * f x)

def dot {ι} (q : QuadSum ι) (a b : ι → Int) := q.val (fun x => a x * b x)

private theorem dot_comm {ι} (q : QuadSum ι) (a b : ι → Int) :
    dot q a b = dot q b a :=
  congrArg q.val (funext (fun x => Int.mul_comm (a x) (b x)))

private theorem sum_zero {ι} (q : QuadSum ι) : q.val (fun _ => 0) = 0 := by
  simpa using q.scale 0 (fun _ => 0)

def rows {ι : Type} (n : Nat) (a : Nat → ι → Int) (x : ι) := total n (fun i => a i x)

private theorem dot_rows {ι} (q : QuadSum ι) (n : Nat) (u : ι → Int) (a : Nat → ι → Int) :
    dot q u (rows n a) = total n (fun i => dot q u (a i)) := by
  induction n with
  | zero => simpa [dot, rows, total] using sum_zero q
  | succ n ih =>
    change q.val (fun x => u x * (rows n a x + a n x)) = _
    simp only [Int.mul_add, q.add]
    change dot q u (rows n a) + dot q u (a n) = _
    rw [ih]; rfl

/-- An equal-norm orthogonal family having a fixed inner product with a
common handle satisfies this integer form of Bessel's inequality. -/
theorem orthogonal_handle_count {ι} (q : QuadSum ι) (n : Nat) (a : Nat → ι → Int)
    (h : ι → Int) (D M H : Int) (hD : 0 < D)
    (orth : ∀ i, i < n → ∀ j, j < n → dot q (a i) (a j) = if i=j then D else 0)
    (proj : ∀ i, i < n → dot q h (a i) = M)
    (norm : dot q h h = H) :
    (n : Int) * (M*M) ≤ D*H := by
  let s := rows n a
  have hs : dot q h s = (n:Int)*M := by
    rw [show dot q h s = total n (fun i => dot q h (a i)) from dot_rows q n h a,
      total_congr proj, total_constant]
  have has (i : Nat) (hi : i<n) : dot q (a i) s = D := by
    rw [show dot q (a i) s = total n (fun j => dot q (a i) (a j)) from dot_rows q n (a i) a,
      total_congr (orth i hi), total_single, if_pos hi]
  have hn : dot q s s = (n:Int)*D := by
    rw [show dot q s s = total n (fun i => dot q s (a i)) from dot_rows q n s a]
    rw [total_congr (fun i hi => (dot_comm q s (a i)).trans (has i hi)), total_constant]
  let r (x : ι) := D*h x-M*s x
  have nonneg := q.sq r
  have expand (x : ι) : r x*r x =
      D*(D*(h x*h x)) + ((-D)*(M*(h x*s x)) + ((-D)*(M*(h x*s x)) + M*(M*(s x*s x)))) := by
    simp only [r, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.neg_neg, Int.mul_left_comm, Int.mul_comm]
    omega
  rw [show (fun x => r x*r x) = _ from funext expand] at nonneg
  simp only [q.add,q.scale] at nonneg
  change 0 ≤ D*(D*dot q h h) + ((-D)*(M*dot q h s) + ((-D)*(M*dot q h s) + M*(M*dot q s s))) at nonneg
  rw [norm,hs,hn] at nonneg
  apply Decidable.byContradiction
  intro bad
  have less : D*H < (n:Int)*(M*M) := by omega
  have mult := Int.mul_lt_mul_of_pos_left less hD
  have e1 : (-D)*(M*((n:Int)*M)) = -(D*((n:Int)*(M*M))) := by
    rw [Int.neg_mul]
    congr 1
    ac_rfl
  have e2 : M*(M*((n:Int)*D)) = D*((n:Int)*(M*M)) := by ac_rfl
  rw [e1,e2] at nonneg
  omega

end Erdos77IntegralPacking
#print axioms Erdos77IntegralPacking.orthogonal_handle_count
