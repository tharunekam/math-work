import Std

namespace Erdos142Interval90.FractionalCrossing

def total (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem empty_total (f : α → Nat) : total [] f = 0 := rfl
private theorem cons_total (a : α) (xs : List α) (f : α → Nat) :
    total (a::xs) f = f a + total xs f := by simp [total]

private theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [cons_total,ih,Nat.zero_add]

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun a => f a+g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [cons_total,cons_total,cons_total,ih]
    omega

theorem total_mono (xs : List α) (f g : α → Nat) (le : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [cons_total,cons_total]
    exact Nat.add_le_add (le a (by simp)) (ih (fun x h => le x (List.mem_cons_of_mem a h)))

private theorem total_congr (xs : List α) (f g : α → Nat) (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_mono xs f g (fun x h => (eq x h).le))
    (total_mono xs g f (fun x h => (eq x h).ge))

private theorem total_mul (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => rw [cons_total,cons_total,ih,Nat.mul_add]

private theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simpa only [empty_total] using (total_zero ys).symm
  | cons a xs ih =>
    rw [cons_total,ih,←total_add]
    apply total_congr
    intro y _
    exact (cons_total a xs (fun x => f x y)).symm

def amount (flag : Bool) (w : Nat) := if flag then w else 0

theorem weak_duality (rows : List α) (cols : List β) (hit : α → β → Bool)
    (pack : α → Nat) (cover : β → Nat) (d s : Nat)
    (packed : ∀ c ∈ cols, total rows (fun r => amount (hit r c) (pack r)) ≤ d)
    (covered : ∀ r ∈ rows, s ≤ total cols (fun c => amount (hit r c) (cover c))) :
    s * total rows pack ≤ d * total cols cover := by
  calc
    s * total rows pack = total rows (fun r => s * pack r) := (total_mul rows s pack).symm
    _ ≤ total rows (fun r => pack r * total cols (fun c => amount (hit r c) (cover c))) := by
      apply total_mono
      intro r hr
      rw [Nat.mul_comm s]
      exact Nat.mul_le_mul_left _ (covered r hr)
    _ = total rows (fun r => total cols (fun c => pack r * amount (hit r c) (cover c))) := by
      apply total_congr
      intro r _
      exact (total_mul _ _ _).symm
    _ = total cols (fun c => total rows (fun r => pack r * amount (hit r c) (cover c))) := swap _ _ _
    _ = total cols (fun c => cover c * total rows (fun r => amount (hit r c) (pack r))) := by
      apply total_congr
      intro c _
      rw [←total_mul]
      apply total_congr
      intro r _
      cases hb : hit r c <;> simp [amount,hb,Nat.mul_comm]
    _ ≤ total cols (fun c => d * cover c) := by
      apply total_mono
      intro c hc
      rw [Nat.mul_comm d]
      exact Nat.mul_le_mul_left _ (packed c hc)
    _ = d * total cols cover := total_mul _ _ _

#print axioms weak_duality
end Erdos142Interval90.FractionalCrossing
