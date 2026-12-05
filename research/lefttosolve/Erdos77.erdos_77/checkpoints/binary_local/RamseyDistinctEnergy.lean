prelude
import RamseyPuncturedEnergy
import RamseyExteriorTriple

namespace Erdos77DistinctEnergy

open Erdos77TripleEnergy Erdos77PuncturedEnergy Erdos77ExteriorTriple

private theorem total_mono {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    simp only [total]
    omega

/-- Remove the two forced self-correlations from the exact energy before averaging.
For n at least three the mean of the remaining squares is n+3+3/(n-2). -/
theorem taking_out_two {n u v : Nat} (uN : u < n) (vN : v < n) (uv : u ≠ v)
    (t : Nat → Int) (tu : t u = -1) (tv : t v = -1)
    (energy : total n (fun i => t i*t i) = (n : Int)*n+n-1) :
    ∃ i, i < n ∧ i ≠ u ∧ i ≠ v ∧ (n : Int)+3 < t i*t i := by
  by_cases ans : ∃ i, i < n ∧ i ≠ u ∧ i ≠ v ∧ (n : Int)+3 < t i*t i
  · exact ans
  · have bound (i : Nat) (hi : i < n) :
        t i*t i ≤ ((n : Int)+3 - (if u=i then (n : Int)+2 else 0)) -
          (if v=i then (n : Int)+2 else 0) := by
      by_cases a : u = i
      · subst i; simp [tu, Ne.symm uv]; omega
      · by_cases b : v = i
        · subst i; simp [tv, uv]; omega
        · have limited : t i*t i ≤ (n : Int)+3 := by
            by_cases big : (n : Int)+3 < t i*t i
            · exact False.elim (ans ⟨i,hi,Ne.symm a,Ne.symm b,big⟩)
            · omega
          simpa [a,b] using limited
    have h := total_mono bound
    rw [energy, total_sub, total_sub, total_constant, total_single, total_single, if_pos uN, if_pos vN,
      Int.mul_add] at h
    omega

theorem punctured_triple_total {n u v : Nat} (a : Nat → Nat → Int)
    (sign : ∀ x, x < n → (a u x = 1 ∨ a u x = -1) ∧ (a v x = 1 ∨ a v x = -1))
    (gram : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x * a k y) =
      if x = y then (n : Int) else -1)
    (pair : total n (fun x => a u x * a v x) = -1) :
    let t := correlation n a (fun x => a u x * a v x)
    total n (fun i => t i*t i) = (n : Int)*n+n-1 := by
  dsimp only
  rw [punctured_energy n a _ gram, pair]
  have square : total n (fun x => (a u x * a v x)*(a u x * a v x)) = n := by
    calc
      _ = total n (fun _ => (1 : Int)) := by
        apply total_congr
        intro x hx
        rcases signed_mul (sign x hx).1 (sign x hx).2 with h | h <;> rw [h] <;> decide
      _ = _ := by rw [total_constant,Int.mul_one]
  rw [square,Int.add_mul,Int.one_mul]; omega

theorem punctured_distinct_squared {n u v : Nat} (uN : u < n) (vN : v < n) (uv : u ≠ v)
    (a : Nat → Nat → Int)
    (sign : ∀ x, x < n → (a u x = 1 ∨ a u x = -1) ∧ (a v x = 1 ∨ a v x = -1))
    (gram : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x * a k y) =
      if x = y then (n : Int) else -1)
    (hu : total n (a u) = -1) (hv : total n (a v) = -1)
    (pair : total n (fun x => a u x * a v x) = -1) :
    let t := correlation n a (fun x => a u x * a v x)
    ∃ i, i < n ∧ i ≠ u ∧ i ≠ v ∧ (n : Int)+3 < t i*t i := by
  dsimp only
  apply taking_out_two uN vN uv
  · change total n (fun x => a u x * (a u x * a v x)) = -1
    rw [← hv]
    apply total_congr; intro x hx
    rcases (sign x hx).1 with h | h <;> simp [h]
  · change total n (fun x => a v x * (a u x * a v x)) = -1
    rw [← hu]
    apply total_congr; intro x hx
    rcases (sign x hx).2 with h | h <;> simp [h]
  · exact punctured_triple_total a sign gram pair

end Erdos77DistinctEnergy

#print axioms Erdos77DistinctEnergy.taking_out_two
#print axioms Erdos77DistinctEnergy.punctured_triple_total
#print axioms Erdos77DistinctEnergy.punctured_distinct_squared
