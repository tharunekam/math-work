prelude
import PeriodTail
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Lcm

namespace Erdos711Period

/-- An entry for each integer in (u,u+s], listed in reverse order. -/
def window (u : Nat) : Nat → List Nat
  | 0 => []
  | s + 1 => (u + s + 1) :: window u s

def hit (q x : Nat) : Nat := if q ∣ x then 1 else 0

theorem hits_floor (u s q : Nat) :
    total (window u s) (hit q) + u / q = (u + s) / q := by
  induction s with
  | zero => simp [window, total]
  | succ s ih =>
    change hit q (u+s+1) + total (window u s) (hit q) + u/q = (u+s+1)/q
    rw [Nat.succ_div]
    unfold hit at *
    omega

theorem hits_le (u s q : Nat) :
    total (window u s) (hit q) ≤ s / q + 1 := by
  have h := hits_floor u s q
  by_cases hq : q = 0
  · subst q
    simp at h ⊢
    omega
  · have pos : 0 < q := Nat.pos_of_ne_zero hq
    rw [Nat.add_div pos] at h
    split at h <;> omega

theorem total_append (xs ys : List α) (w : α → Nat) :
    total (xs ++ ys) w = total xs w + total ys w := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem total_map (xs : List α) (f : α → β) (w : β → Nat) :
    total (xs.map f) w = total xs (fun x => w (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem total_flatMap (xs : List α) (f : α → List β) (w : β → Nat) :
    total (xs.flatMap f) w = total xs (fun x => total (f x) w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, total_append, ih]

theorem hit_lcm (d q x : Nat) : hit (d.lcm q) x = hit q x * hit d x := by
  by_cases hd : d ∣ x <;> by_cases hq : q ∣ x <;> simp [hit, Nat.lcm_dvd_iff, hd, hq]

/-- Least common multiples with multiplicity over all ordered k-tuples of entries in ds. -/
noncomputable def tupleLcms (ds : List Nat) : Nat → List Nat
  | 0 => [1]
  | k + 1 => ds.flatMap (fun d => (tupleLcms ds k).map (Nat.lcm d))

theorem moment_expansion (ds : List Nat) (k x : Nat) :
    total (tupleLcms ds k) (fun q => hit q x) = (total ds (fun d => hit d x)) ^ k := by
  induction k with
  | zero => simp [tupleLcms, total, hit]
  | succ k ih =>
    simp only [tupleLcms, total_flatMap, total_map, hit_lcm, total_mul, ih]
    simp only [Nat.mul_comm (total ds (fun d => hit d x) ^ k)]
    rw [total_mul, Nat.pow_succ, Nat.mul_comm]

/-- The error in replacing each tuple's count by its floored volume is at most one
per ordered tuple, uniformly over the left endpoint. -/
theorem interval_moment (ds : List Nat) (k u s : Nat) :
    total (window u s) (fun x => (total ds (fun d => hit d x)) ^ k) ≤
      total (tupleLcms ds k) (fun q => s / q) + (tupleLcms ds k).length := by
  calc
    _ = total (window u s) (fun x => total (tupleLcms ds k) (fun q => hit q x)) := by
      simp only [moment_expansion]
    _ = total (tupleLcms ds k) (fun q => total (window u s) (hit q)) :=
      total_comm _ _ _
    _ ≤ total (tupleLcms ds k) (fun q => s/q + 1) := total_le _ (fun q _ => hits_le u s q)
    _ = _ := by rw [total_add, total_const, Nat.mul_one]

theorem tupleLcms_length (ds : List Nat) (k : Nat) :
    (tupleLcms ds k).length = ds.length ^ k := by
  induction k with
  | zero => simp [tupleLcms]
  | succ k ih =>
    have h := total_flatMap ds (fun d => (tupleLcms ds k).map (Nat.lcm d)) (fun _ => 1)
    simp only [total_const, Nat.mul_one, List.length_map, ih] at h
    simpa [tupleLcms, Nat.pow_succ, Nat.mul_comm] using h

#print axioms interval_moment
#print axioms tupleLcms_length
end Erdos711Period
