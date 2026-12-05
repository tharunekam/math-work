import Std

namespace FleetHelpers.StarDual

/-- Sum a nonnegative integer reward on a list, retaining repeated occurrences. -/
def total {α : Type} (p : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => p x + total p xs

theorem total_mono {α : Type} (xs : List α) (p q : α → Nat)
    (h : ∀ x ∈ xs, p x ≤ q x) : total p xs ≤ total q xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change p x + total p xs ≤ q x + total q xs
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; omega

theorem total_scale {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.mul_add]

theorem total_zero {α : Type} (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem transpose {α β : Type} (xs : List α) (ys : List β) (cost : α → β → Nat) :
    total (fun x => total (cost x) ys) xs = total (fun y => total (fun x => cost x y) xs) ys := by
  induction ys with
  | nil => simpa [total] using total_zero xs
  | cons y ys ih =>
    change total (fun x => cost x y + total (cost x) ys) xs =
      total (fun x => cost x y) xs + total (fun z => total (fun x => cost x z) xs) ys
    rw [total_add, ih]

/-- A list of nonnegative resource prices proves a bound on the whole multiset. -/
theorem bound {α β : Type} (xs : List α) (coords : List β) (scale : Nat)
    (reward : α → Nat) (use : α → β → Nat) (price capacity : β → Nat)
    (pointwise : ∀ x ∈ xs, scale * reward x ≤ total (fun c => price c * use x c) coords)
    (feasible : ∀ c ∈ coords, total (fun x => use x c) xs ≤ capacity c) :
    scale * total reward xs ≤ total (fun c => price c * capacity c) coords := by
  rw [← total_scale]
  calc
    _ ≤ total (fun x => total (fun c => price c * use x c) coords) xs :=
      total_mono xs _ _ pointwise
    _ = total (fun c => total (fun x => price c * use x c) xs) coords :=
      transpose xs coords _
    _ ≤ _ := by
      apply total_mono
      intro c hc
      rw [total_scale]
      exact Nat.mul_le_mul_left _ (feasible c hc)

/-- Summing anchored bounds on ordered incidences pays exactly twice for each pair.
    Each exceptional pair with price `penalty` restores that price once. -/
theorem pair_bound {α β : Type} (xs : List α) (coords : List β)
    (scale edges pricePerException exceptions : Nat) (degree : α → Nat)
    (use : α → β → Nat) (price capacity : β → Nat)
    (handshake : 2 * edges ≤ total degree xs + 2 * pricePerException * exceptions)
    (pointwise : ∀ x ∈ xs, scale * degree x ≤ total (fun c => price c * use x c) coords)
    (feasible : ∀ c ∈ coords, total (fun x => use x c) xs ≤ capacity c) :
    scale * (2 * edges) ≤ total (fun c => price c * capacity c) coords +
      scale * (2 * pricePerException * exceptions) := by
  have h := Nat.mul_le_mul_left scale handshake
  rw [Nat.mul_add] at h
  exact Nat.le_trans h (Nat.add_le_add_right (bound xs coords scale degree use price capacity pointwise feasible) _)

end FleetHelpers.StarDual

#print axioms FleetHelpers.StarDual.bound
#print axioms FleetHelpers.StarDual.pair_bound
