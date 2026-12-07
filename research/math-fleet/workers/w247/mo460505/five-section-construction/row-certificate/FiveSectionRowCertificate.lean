prelude
import Init.Data.List.Basic
import Init.Tactics

namespace FiveSection

structure Arithmetic (F : Type) [OfNat F 0] [Add F] [Mul F] : Prop where
  zero_add : ∀ a : F, 0 + a = a
  add_shuffle : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d)
  mul_zero : ∀ a : F, a * 0 = 0
  zero_mul : ∀ a : F, 0 * a = 0
  mul_add : ∀ a b c : F, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : F, (a + b) * c = a * c + b * c
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)

variable {F I J : Type} [OfNat F 0] [Add F] [Mul F]

def total (indices : List I) (f : I → F) : F :=
  match indices with
  | [] => 0
  | i :: is => f i + total is f

theorem total_congr (indices : List I) (f g : I → F) (h : ∀ i, f i = g i) :
    total indices f = total indices g := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    change f i + total is f = g i + total is g
    rw [h i, ih]

theorem total_zero (a : Arithmetic F) (is : List I) :
    total is (fun _ => (0 : F)) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change 0 + total is _ = 0
    rw [ih, a.zero_add]

theorem total_add (a : Arithmetic F) (is : List I) (f g : I → F) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => exact (a.zero_add 0).symm
  | cons i is ih =>
    change (f i + g i) + total is _ = (f i + total is f) + (g i + total is g)
    rw [ih]
    exact a.add_shuffle _ _ _ _

theorem left_mul_total (a : Arithmetic F) (is : List I) (w : F) (f : I → F) :
    w * total is f = total is (fun i => w * f i) := by
  induction is with
  | nil => exact a.mul_zero _
  | cons i is ih =>
    change w * (f i + total is f) = w * f i + total is _
    rw [a.mul_add, ih]

theorem total_mul_right (a : Arithmetic F) (is : List I) (w : F) (f : I → F) :
    total is f * w = total is (fun i => f i * w) := by
  induction is with
  | nil => exact a.zero_mul _
  | cons i is ih =>
    change (f i + total is f) * w = f i * w + total is _
    rw [a.add_mul, ih]

theorem transpose_total (a : Arithmetic F) (is : List I) (js : List J) (f : I → J → F) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil => exact (total_zero a js).symm
  | cons i is ih =>
    change total js (f i) + total is (fun k => total js (f k)) =
      total js (fun j => f i j + total is (fun k => f k j))
    rw [ih]
    exact (total_add a js _ _).symm

theorem row_certificate (a : Arithmetic F) (is : List I) (js : List J)
    (matrix : I → J → F) (weights : I → F) (target x : J → F)
    (columns : ∀ j, total is (fun i => weights i * matrix i j) = target j)
    (equations : ∀ i, total js (fun j => matrix i j * x j) = 0) :
    total js (fun j => target j * x j) = 0 := by
  let t1 := total js (fun j => total is (fun i => weights i * matrix i j) * x j)
  let t2 := total js (fun j => total is (fun i => (weights i * matrix i j) * x j))
  let t3 := total is (fun i => total js (fun j => (weights i * matrix i j) * x j))
  let t4 := total is (fun i => total js (fun j => weights i * (matrix i j * x j)))
  let t5 := total is (fun i => weights i * total js (fun j => matrix i j * x j))
  have h1 : total js (fun j => target j * x j) = t1 :=
    total_congr js _ _ (fun j => congrArg (fun c => c * x j) (columns j).symm)
  have h2 : t1 = t2 :=
    total_congr js _ _ (fun j => total_mul_right a is _ _)
  have h3 : t2 = t3 :=
    transpose_total a js is (fun j i => (weights i * matrix i j) * x j)
  have h4 : t3 = t4 :=
    total_congr is _ _ (fun i => total_congr js _ _ (fun j => a.mul_assoc _ _ _))
  have h5 : t4 = t5 :=
    total_congr is _ _ (fun i => (left_mul_total a js _ _).symm)
  have h6 : t5 = total is (fun _ => (0 : F)) :=
    total_congr is _ _ (fun i => by rw [equations i, a.mul_zero])
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (total_zero a is))))))

#print axioms row_certificate

end FiveSection
