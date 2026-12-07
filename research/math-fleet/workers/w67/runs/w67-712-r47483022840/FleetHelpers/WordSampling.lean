prelude
import Init.Omega
import Init.Data.Int.Lemmas
import Init.Data.List.Basic

namespace FleetHelpers.WordSampling
variable {C : Type}

def total {A : Type} (xs : List A) (f : A → Int) : Int :=
  match xs with
  | [] => 0
  | x::tail => f x + total tail f

theorem total_add {A : Type} (xs : List A) (f g : A → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega

theorem total_scale {A : Type} (xs : List A) (z : Int) (f : A → Int) :
    total xs (fun x => z*f x) = z * total xs f := by
  induction xs with
  | nil => exact (Int.mul_zero z).symm
  | cons x xs ih => simp only [total,ih,Int.mul_add]

theorem total_const {A : Type} (xs : List A) (z : Int) :
    total xs (fun _ => z) = (xs.length : Int)*z := by
  induction xs with
  | nil => exact (Int.zero_mul z).symm
  | cons x xs ih => simp only [total,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]; omega

theorem total_ext {A : Type} (xs : List A) (f g : A → Int) (eq : ∀ a, f a=g a) :
    total xs f=total xs g := by rw [show f=g from funext eq]

/-- Sum over all words of the given length drawn independently from the finite alphabet.
Repeated letters in the alphabet encode arbitrary common-denominator rational weights. -/
def draw (alphabet : List C) : Nat → (List C → Int) → Int
  | 0, f => f []
  | n+1, f => total alphabet (fun a => draw alphabet n (fun rest => f (a::rest)))

def subscore : Nat → (List C → Int) → List C → Int
  | 0, f, _ => f []
  | _+1, _, [] => 0
  | j+1, f, a::rest =>
      subscore j (fun w => f (a::w)) rest + subscore (j+1) f rest

theorem draw_add (A : List C) (n : Nat) (f g : List C → Int) :
    draw A n (fun w => f w+g w) = draw A n f+draw A n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [draw]
    rw [← total_add]
    apply total_ext
    intro a
    exact ih (fun w => f (a::w)) (fun w => g (a::w))

def ways (m : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => m*ways m n 0
  | n+1, j+1 => ways m n j + m*ways m n (j+1)

theorem draw_const (A : List C) (n : Nat) (z : Int) :
    draw A n (fun _ => z)=ways (A.length : Int) n 0*z := by
  induction n with
  | zero => exact (Int.one_mul z).symm
  | succ n ih =>
    simp only [draw,ways,ih,total_const,Int.mul_assoc]

/-- Exact marginal identity, uniform in the sample size and the arity of the score. -/
theorem marginal (A : List C) (n j : Nat) (f : List C → Int) :
    draw A n (subscore j f) = ways (A.length : Int) n j * draw A j f := by
  induction n generalizing j f with
  | zero =>
    cases j with
    | zero => exact (Int.one_mul _).symm
    | succ j => exact (Int.zero_mul _).symm
  | succ n ih =>
    cases j with
    | zero => exact draw_const A (n+1) (f [])
    | succ j =>
      change total A (fun a => draw A n (fun w =>
        subscore j (fun v => f (a::v)) w + subscore (j+1) f w)) = _
      simp only [draw_add,ih,total_add,total_scale,total_const,ways,Int.add_mul,Int.mul_assoc]
      simp only [draw, Int.mul_left_comm]

theorem total_le {A : Type} (xs : List A) (f : A → Int) (z : Int) (ub : ∀ x, x∈xs → f x≤z) :
    total xs f ≤ (xs.length : Int)*z := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have one := ub a (List.Mem.head _)
    have tail := ih (fun x hx => ub x (List.Mem.tail a hx))
    simp only [total,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem draw_le (A : List C) (n : Nat) (f : List C → Int) (B : Int)
    (ub : ∀ w, w.length=n → f w ≤ B) :
    draw A n f ≤ ways (A.length : Int) n 0 * B := by
  induction n generalizing f with
  | zero => simpa [draw,ways] using ub [] rfl
  | succ n ih =>
    rw [draw,ways,Int.mul_assoc]
    apply total_le
    intro a _
    apply ih (fun w => f (a::w))
    intro w hw
    apply ub
    simp only [List.length_cons,hw]

/-- An upper bound on the distinct-position score of each length-n word gives an
upper bound on the score of j independent draws, including all colour collisions. -/
theorem transfer (A : List C) (n j : Nat) (f : List C → Int) (B : Int)
    (ub : ∀ w, w.length=n → subscore j f w ≤ B) :
    ways (A.length : Int) n j * draw A j f ≤ ways (A.length : Int) n 0 * B := by
  rw [← marginal]
  exact draw_le A n _ B ub

#print axioms marginal
#print axioms transfer
end FleetHelpers.WordSampling
