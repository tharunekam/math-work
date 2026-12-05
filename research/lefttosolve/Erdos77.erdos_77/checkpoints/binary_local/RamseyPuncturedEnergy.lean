prelude
import RamseyTripleEnergy

namespace Erdos77PuncturedEnergy

open Erdos77TripleEnergy

theorem total_sub (n : Nat) (f g : Nat → Int) :
    total n (fun k => f k - g k) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem energy_expansion (n : Nat) (a : Nat → Nat → Int) (v : Nat → Int) :
    total n (fun k => correlation n a v k * correlation n a v k) =
      total n (fun x => total n (fun y =>
        (v x * v y) * total n (fun k => a k x * a k y))) := by
  calc
    _ = total n (fun k => total n (fun x => total n (fun y =>
      (a k x * v x) * (a k y * v y)))) := by
      apply total_congr; intro k _; exact product_totals n _
    _ = total n (fun x => total n (fun y => total n (fun k =>
      (a k x * v x) * (a k y * v y)))) := by
      rw [total_comm n n (fun k x => total n (fun y => (a k x * v x) * (a k y * v y)))]
      apply total_congr; intro x _; exact total_comm n n _
    _ = _ := by
      apply total_congr; intro x _
      apply total_congr; intro y _
      rw [← total_scale]
      apply total_congr; intro k _
      simp only [Int.mul_left_comm, Int.mul_comm]

/-- The Gram matrix obtained by deleting the constant row of an orthogonal sign
table has diagonal n and off-diagonal -1. Its energy loses exactly the squared
sum of the signal relative to the untrimmed squared norm n+1. -/
theorem punctured_energy (n : Nat) (a : Nat → Nat → Int) (v : Nat → Int)
    (gram : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x * a k y) =
      if x = y then (n : Int) else -1) :
    total n (fun k => correlation n a v k * correlation n a v k) =
      ((n : Int) + 1) * total n (fun x => v x * v x) - total n v * total n v := by
  rw [energy_expansion]
  calc
    _ = total n (fun x => total n (fun y =>
        (if x = y then ((n : Int)+1) * (v x * v x) else 0) - v x * v y)) := by
      apply total_congr; intro x hx
      apply total_congr; intro y hy
      rw [gram x hx y hy]
      by_cases h : x = y
      · subst y
        simp only [ite_true, Int.add_mul, Int.one_mul]
        rw [Int.mul_comm (v x * v x)]
        omega
      · simp [h]
    _ = total n (fun x => ((n : Int)+1) * (v x * v x) - total n (fun y => v x * v y)) := by
      apply total_congr; intro x hx
      rw [total_sub, total_single, if_pos hx]
    _ = _ := by rw [total_sub, total_scale, ← product_totals]

/-- Distinct row pairs in the punctured balanced sign table force a third
row with squared correlation strictly larger than the order. -/
theorem punctured_distinct_third {n : Nat} (hn : 2 ≤ n) (a : Nat → Nat → Int) (u v : Nat)
    (sign : ∀ x, x < n → (a u x = 1 ∨ a u x = -1) ∧ (a v x = 1 ∨ a v x = -1))
    (gram : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x * a k y) =
      if x = y then (n : Int) else -1)
    (hu : total n (a u) = -1) (hv : total n (a v) = -1)
    (pair : total n (fun x => a u x * a v x) = -1) :
    let t := correlation n a (fun x => a u x * a v x)
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ (n : Int) < t k * t k := by
  let p := fun x => a u x * a v x
  let t := correlation n a p
  change ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ (n : Int) < t k * t k
  have square : total n (fun x => p x * p x) = n := by
    calc
      _ = total n (fun _ => (1 : Int)) := by
        apply total_congr; intro x hx
        obtain ⟨h1,h2⟩ := sign x hx
        dsimp only [p]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1,h2] <;> decide
      _ = _ := by rw [total_constant]; simp
  have energy := punctured_energy n a p gram
  change total n p = -1 at pair
  rw [square, pair, Int.add_mul, Int.one_mul] at energy
  have large : ∃ k, k < n ∧ (n : Int) < t k * t k := by
    by_cases h : ∃ k, k < n ∧ (n : Int) < t k * t k
    · exact h
    · have all_small (k : Nat) (hk : k < n) : t k * t k ≤ n := by
        by_cases big : (n : Int) < t k * t k
        · exact False.elim (h ⟨k,hk,big⟩)
        · omega
      have bound := total_le_constant all_small
      change total n (fun k => correlation n a p k * correlation n a p k) ≤ _ at bound
      rw [energy] at bound
      omega
  have at_u : t u = -1 := by
    change total n (fun x => a u x * (a u x * a v x)) = -1
    rw [← hv]
    apply total_congr; intro x hx
    rcases (sign x hx).1 with eq | eq <;> simp [eq]
  have at_v : t v = -1 := by
    change total n (fun x => a v x * (a u x * a v x)) = -1
    rw [← hu]
    apply total_congr; intro x hx
    rcases (sign x hx).2 with eq | eq <;> simp [eq]
  obtain ⟨k,hk,h⟩ := large
  refine ⟨k,hk,?_,?_,h⟩
  · intro eq
    subst k; rw [at_u] at h; omega
  · intro eq
    subst k; rw [at_v] at h; omega

end Erdos77PuncturedEnergy

#print axioms Erdos77PuncturedEnergy.energy_expansion
#print axioms Erdos77PuncturedEnergy.punctured_energy
#print axioms Erdos77PuncturedEnergy.punctured_distinct_third
