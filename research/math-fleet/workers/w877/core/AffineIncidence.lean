import Std

namespace Erdos159AffineCore

def total {A : Type} : List A → (A → Nat) → Nat
  | [], _ => 0
  | x :: xs, w => w x + total xs w

private theorem const_total {A : Type} (xs : List A) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => exact (Nat.zero_mul n).symm
  | cons x xs ih =>
    simp only [total, List.length_cons, Nat.succ_mul, ih]
    exact Nat.add_comm _ _

private theorem add_total {A : Type} (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, ih]
    omega

private theorem mul_total {A : Type} (xs : List A) (c : Nat) (f : A → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero c).symm
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

private theorem mono_total {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

theorem transpose_total {A B : Type} (xs : List A) (ys : List B) (w : A → B → Nat) :
    total xs (fun x => total ys (w x)) = total ys (fun y => total xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [const_total, Nat.mul_zero]
  | cons x xs ih =>
    change total ys (w x) + total xs (fun p => total ys (w p)) =
      total ys (fun i => w x i + total xs (fun p => w p i))
    rw [add_total, ih]

theorem incidence_capacity {P L I : Type} (points : List P) (lines : List L)
    (slots : L → List I) (weight : P → L → I → Nat) (q h : Nat)
    (regular : ∀ p ∈ points, total lines (fun l => total (slots l) (weight p l)) = q)
    (capacity : ∀ l ∈ lines, ∀ i ∈ slots l, total points (fun p => weight p l i) ≤ h) :
    q * points.length ≤ h * total lines (fun l => (slots l).length) := by
  have onLine (l : L) (hl : l ∈ lines) :
      total points (fun p => total (slots l) (weight p l)) ≤ h * (slots l).length := by
    calc
      _ = total (slots l) (fun i => total points (fun p => weight p l i)) :=
        transpose_total points (slots l) (fun p i => weight p l i)
      _ ≤ total (slots l) (fun _ => h) := mono_total _ _ _ (capacity l hl)
      _ = (slots l).length * h := const_total _ _
      _ = _ := Nat.mul_comm _ _
  calc
    q * points.length = points.length * q := Nat.mul_comm _ _
    _ = total points (fun _ => q) := (const_total _ _).symm
    _ ≤ total points (fun p => total lines (fun l => total (slots l) (weight p l))) :=
      mono_total _ _ _ (by
        intro p hp
        simpa only [regular p hp] using Nat.le_refl q)
    _ = total lines (fun l => total points (fun p => total (slots l) (weight p l))) :=
      transpose_total points lines (fun p l => total (slots l) (weight p l))
    _ ≤ total lines (fun l => h * (slots l).length) := mono_total _ _ _ onLine
    _ = _ := mul_total _ _ _

theorem sharp_affine_bound {P L I : Type} (points : List P) (lines : List L)
    (slots : L → List I) (weight : P → L → I → Nat) (core : L → Nat) (q h : Nat)
    (positive : 0 < q) (small : h ≤ q) (lineCount : lines.length = q * q)
    (regular : ∀ p ∈ points, total lines (fun l => total (slots l) (weight p l)) = q)
    (capacity : ∀ l ∈ lines, ∀ i ∈ slots l, total points (fun p => weight p l i) ≤ h)
    (coreCap : ∀ l ∈ lines, core l ≤ 2)
    (disjointCap : ∀ l ∈ lines, core l + (slots l).length ≤ 5) :
    points.length + total lines core ≤ 2 * q * q + 3 * h * q := by
  have incid := incidence_capacity points lines slots weight q h regular capacity
  have localBound (l : L) (hl : l ∈ lines) :
      q * core l + h * (slots l).length ≤ 2 * q + 3 * h := by
    let k := q - h
    have split : q = h + k := by
      dsimp [k]
      omega
    have a := Nat.mul_le_mul_left h (disjointCap l hl)
    have b := Nat.mul_le_mul_left k (coreCap l hl)
    rw [Nat.mul_add] at a
    rw [split, Nat.add_mul]
    omega
  have scaled : (points.length + total lines core) * q ≤ (2 * q * q + 3 * h * q) * q := by
    calc
      _ = q * points.length + q * total lines core := by rw [Nat.mul_comm _ q, Nat.mul_add]
      _ ≤ h * total lines (fun l => (slots l).length) + q * total lines core :=
        Nat.add_le_add_right incid _
      _ = total lines (fun l => q * core l + h * (slots l).length) := by
        rw [add_total, mul_total, mul_total, Nat.add_comm]
      _ ≤ total lines (fun _ => 2 * q + 3 * h) := mono_total _ _ _ localBound
      _ = lines.length * (2 * q + 3 * h) := const_total _ _
      _ = _ := by
        rw [lineCount, Nat.mul_add, Nat.add_mul]
        congr 1 <;> ac_rfl
  exact Nat.le_of_mul_le_mul_right scaled positive

#print axioms Erdos159AffineCore.transpose_total
#print axioms Erdos159AffineCore.incidence_capacity
#print axioms Erdos159AffineCore.sharp_affine_bound

end Erdos159AffineCore
