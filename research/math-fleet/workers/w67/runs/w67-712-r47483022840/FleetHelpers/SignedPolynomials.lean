prelude
import Init.Omega
import Init.Data.List.Notation

namespace FleetHelpers.SignedPolynomials

abbrev Poly := List Nat
def ev (t : Nat) : Poly → Nat
  | [] => 0
  | c :: a => c + t * ev t a

def plus : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | c :: a, d :: b => (c+d) :: plus a b

def scale (k : Nat) : Poly → Poly
  | [] => []
  | c :: a => (k*c) :: scale k a

def times : Poly → Poly → Poly
  | [], _ => []
  | _ :: _, [] => []
  | c :: a, d :: b => plus (scale c (d::b)) (0 :: times a (d::b))

def shift : Poly → Poly
  | [] => []
  | c :: a => plus [c] (times [1,1] (shift a))

theorem ev_plus (t : Nat) (a b : Poly) : ev t (plus a b) = ev t a + ev t b := by
  induction a generalizing b with
  | nil => simp [plus, ev]
  | cons c a ih =>
    cases b with
    | nil => simp [plus, ev]
    | cons d b => simp only [plus, ev, ih, Nat.mul_add]; omega

theorem ev_scale (k t : Nat) (a : Poly) : ev t (scale k a) = k * ev t a := by
  induction a with
  | nil => simp [scale, ev]
  | cons c a ih =>
    simp only [scale, ev, ih, Nat.mul_add]
    rw [Nat.mul_left_comm t k]

theorem ev_times (t : Nat) (a b : Poly) : ev t (times a b) = ev t a * ev t b := by
  induction a with
  | nil => simp [times, ev]
  | cons c a ih =>
    cases b with
    | nil => simp [times, ev]
    | cons d b =>
      simp only [times, ev_plus, ev_scale, ev, Nat.zero_add, Nat.add_mul, Nat.mul_assoc] at *
      exact congrArg (fun v => c*(d+t*ev t b)+t*v) ih

theorem ev_shift (t : Nat) (a : Poly) : ev t (shift a) = ev (t+1) a := by
  induction a with
  | nil => rfl
  | cons h a ih =>
    simp only [shift, ev_plus, ev_times, ev, ih, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    rw [Nat.add_comm 1 t]

end FleetHelpers.SignedPolynomials
