import Lean

namespace MO515077.TerminalStarCapacity

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

theorem add_total {α : Type} (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

theorem zero_total {α : Type} (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem swap_incidence {α β : Type} (incident : α → β → Nat) (xs : List α) (ys : List β) :
    total (fun x => total (incident x) ys) xs =
      total (fun y => total (fun x => incident x y) xs) ys := by
  induction xs with
  | nil => simp only [total, zero_total]
  | cons x xs ih =>
    change total (incident x) ys + total (fun a => total (incident a) ys) xs =
      total (fun y => incident x y + total (fun a => incident a y) xs) ys
    rw [add_total, ih]

theorem min_total {α : Type} (f : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, 1 ≤ f x) : xs.length ≤ total f xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [List.length_cons, total]; omega

theorem max_total {α : Type} (f : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ 3) : total f xs ≤ 3 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [List.length_cons, total]; omega

/-- Every selected target star contains an unoccupied site. Each such site accounts for at most three stars. -/
theorem occupied_capacity {α β : Type} (incident : α → β → Nat)
    (centers : List α) (unoccupied : List β) (occupied sites : Nat)
    (eachStar : ∀ x ∈ centers, 1 ≤ total (incident x) unoccupied)
    (atMostThree : ∀ y ∈ unoccupied, total (fun x => incident x y) centers ≤ 3)
    (partition : occupied + unoccupied.length = sites) :
    occupied + (centers.length + 2) / 3 ≤ sites := by
  have lo := min_total _ centers eachStar
  have hi := max_total _ unoccupied atMostThree
  rw [swap_incidence incident centers unoccupied] at lo
  omega

#print axioms MO515077.TerminalStarCapacity.occupied_capacity
end MO515077.TerminalStarCapacity
