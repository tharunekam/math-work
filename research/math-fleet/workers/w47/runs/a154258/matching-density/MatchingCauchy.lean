module

prelude
public import GreedyMatching
import Init.RCases

@[expose] public section

namespace A154258.GreedyMatching

theorem total_const {α : Type} (xs : List α) (k : Nat) :
    total (fun _ => k) xs = xs.length * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons a xs ih => simp only [total, List.length_cons, ih, Nat.succ_mul]; omega

theorem total_left_mul {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    total (fun x => k * f x) xs = k * total f xs := by
  induction xs with
  | nil => exact (Nat.mul_zero k).symm
  | cons a xs ih => simp only [total, ih, Nat.mul_add]

theorem total_right_mul {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    total (fun x => f x * k) xs = total f xs * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons a xs ih => simp only [total, ih, Nat.add_mul]

theorem mul_pair_le_squares (a b : Nat) : a*b + b*a ≤ a*a + b*b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b-a, by omega⟩
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d a]; omega
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a-b, by omega⟩
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d b]; omega

/-- Cauchy–Schwarz against the constant vector, proved by summing the
two-variable square bound over all ordered pairs. -/
theorem list_cauchy (xs : List Nat) :
    total id xs * total id xs ≤ xs.length * total (fun x => x*x) xs := by
  have h :
      total (fun a => total (fun b => a*b + b*a) xs) xs ≤
      total (fun a => total (fun b => a*a + b*b) xs) xs := by
    apply total_mono
    intro a _
    apply total_mono
    intro b _
    exact mul_pair_le_squares a b
  have left (a : Nat) :
      total (fun b => a*b + b*a) xs = a * total id xs + total id xs * a := by
    rw [total_add xs (fun b => a*b) (fun b => b*a)]
    exact (congrArg (fun z => z + total (fun b => b*a) xs) (total_left_mul xs a id)).trans
      (congrArg (fun z => a * total id xs + z) (total_right_mul xs a id))
  have right (a : Nat) :
      total (fun b => a*a + b*b) xs = xs.length * (a*a) + total (fun b => b*b) xs := by
    exact (total_add xs (fun _ => a*a) (fun b => b*b)).trans
      (congrArg (fun c => c + total (fun b => b*b) xs) (total_const xs (a*a)))
  simp only [left, right, total_add, total_left_mul, total_const] at h
  have h1 := total_right_mul xs (total id xs) id
  have h2 := total_left_mul xs (total id xs) id
  change total (fun a => a * total id xs) xs = _ at h1
  change total (fun a => total id xs * a) xs = _ at h2
  rw [h1, h2] at h
  omega

end A154258.GreedyMatching

#print axioms A154258.GreedyMatching.list_cauchy
