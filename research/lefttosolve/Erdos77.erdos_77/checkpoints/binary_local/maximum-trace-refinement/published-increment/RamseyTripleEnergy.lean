prelude
import Init.Data.Int.Lemmas
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erdos77TripleEnergy

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_scale (n : Nat) (c : Int) (f : Nat → Int) :
    total n (fun i => c * f i) = c * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Int.mul_add]

theorem total_comm (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => simpa only [total, Int.add_zero] using ih
  | succ m ih =>
    change total n (fun i => total m (f i) + f i m) = _
    rw [total_add, ih]
    rfl

theorem product_totals (n : Nat) (f : Nat → Int) :
    total n f * total n f = total n (fun x => total n (fun y => f x * f y)) := by
  calc
    _ = total n f * total n f := rfl
    _ = total n (fun x => total n f * f x) := (total_scale n _ _).symm
    _ = _ := by
      apply total_congr
      intro x _
      rw [total_scale, Int.mul_comm]

theorem total_single (n x : Nat) (c : Int) :
    total n (fun y => if x = y then c else 0) = if x < n then c else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih]
    by_cases h : x = n
    · subst x; simp
    · by_cases hlt : x < n
      · simp [h, hlt, Nat.lt_succ_of_lt hlt]
      · have hge : ¬x < n + 1 := by omega
        simp [h, hlt, hge]

theorem total_constant (n : Nat) (c : Int) :
    total n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

def correlation (n : Nat) (a : Nat → Nat → Int) (v : Nat → Int) (k : Nat) : Int :=
  total n (fun x => a k x * v x)

/-- Summing the squared correlations of an arbitrary signal against a square
matrix with orthogonal columns gives its exact energy times the order. -/
theorem correlation_energy (n : Nat) (a : Nat → Nat → Int) (v : Nat → Int)
    (orth : ∀ x, x < n → ∀ y, y < n →
      total n (fun k => a k x * a k y) = if x = y then (n : Int) else 0) :
    total n (fun k => correlation n a v k * correlation n a v k) =
      (n : Int) * total n (fun x => v x * v x) := by
  calc
    _ = total n (fun k => total n (fun x => total n (fun y =>
        (a k x * v x) * (a k y * v y)))) := by
      apply total_congr
      intro k _; exact product_totals n _
    _ = total n (fun x => total n (fun y => total n (fun k =>
        (a k x * v x) * (a k y * v y)))) := by
      rw [total_comm n n (fun k x => total n (fun y => (a k x * v x) * (a k y * v y)))]
      apply total_congr
      intro x _; exact total_comm n n _
    _ = total n (fun x => total n (fun y => if x = y then
        (n : Int) * (v x * v x) else 0)) := by
      apply total_congr
      intro x hx
      apply total_congr
      intro y hy
      calc
        _ = total n (fun k => (v x * v y) * (a k x * a k y)) := by
          apply total_congr
          intro k _
          simp only [Int.mul_left_comm, Int.mul_comm]
        _ = (v x * v y) * (if x = y then (n : Int) else 0) := by
          rw [total_scale, orth x hx y hy]
        _ = _ := by
          by_cases h : x = y
          · subst y; simp [Int.mul_comm]
          · simp [h]
    _ = _ := by
      rw [← total_scale]
      apply total_congr
      intro x hx
      rw [total_single, if_pos hx]

/-- The exact squared energy of the triple correlations of two sign rows. -/
theorem triple_square_sum (n : Nat) (a : Nat → Nat → Int) (u v : Nat)
    (sign : ∀ x, x < n → (a u x = 1 ∨ a u x = -1) ∧ (a v x = 1 ∨ a v x = -1))
    (orth : ∀ x, x < n → ∀ y, y < n →
      total n (fun k => a k x * a k y) = if x = y then (n : Int) else 0) :
    let t := correlation n a (fun x => a u x * a v x)
    total n (fun k => t k * t k) = (n : Int) * n := by
  dsimp only
  rw [correlation_energy n a _ orth]
  congr 1
  calc
    _ = total n (fun _ => (1 : Int)) := by
      apply total_congr
      intro x hx
      obtain ⟨hu, hv⟩ := sign x hx
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> decide
    _ = _ := by rw [total_constant]; simp

theorem total_le_constant {n : Nat} {f : Nat → Int} {b : Int}
    (h : ∀ k, k < n → f k ≤ b) : total n f ≤ (n : Int) * b := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have prev := ih (fun k hk => h k (by omega))
    have last := h n (by omega)
    simp only [total, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem large_value {n : Nat} (hn : 0 < n) {f : Nat → Int}
    (energy : total n f = (n : Int) * n) : ∃ k, k < n ∧ (n : Int) ≤ f k := by
  by_cases exists_large : ∃ k, k < n ∧ (n : Int) ≤ f k
  · exact exists_large
  · have small (k : Nat) (hk : k < n) : f k ≤ (n : Int)-1 := by
      by_cases h : (n : Int) ≤ f k
      · exact False.elim (exists_large ⟨k, hk, h⟩)
      · omega
    have impossible := total_le_constant small
    rw [energy, Int.mul_sub, Int.mul_one] at impossible
    omega

/-- If both selected rows have zero sum, a third, different row must realize
the squared-correlation lower bound. -/
theorem distinct_third {n : Nat} (hn : 0 < n) (a : Nat → Nat → Int) (u v : Nat)
    (sign : ∀ x, x < n → (a u x = 1 ∨ a u x = -1) ∧ (a v x = 1 ∨ a v x = -1))
    (orth : ∀ x, x < n → ∀ y, y < n →
      total n (fun k => a k x * a k y) = if x = y then (n : Int) else 0)
    (first_zero : total n (a u) = 0) (second_zero : total n (a v) = 0) :
    let t := correlation n a (fun x => a u x * a v x)
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ (n : Int) ≤ t k * t k := by
  dsimp only
  obtain ⟨k,hk,h⟩ := large_value hn (triple_square_sum n a u v sign orth)
  have at_u : correlation n a (fun x => a u x * a v x) u = 0 := by
    unfold correlation
    rw [← second_zero]
    apply total_congr
    intro x hx
    rcases (sign x hx).1 with hu | hu <;> simp [hu]
  have at_v : correlation n a (fun x => a u x * a v x) v = 0 := by
    unfold correlation
    rw [← first_zero]
    apply total_congr
    intro x hx
    rcases (sign x hx).2 with hv | hv <;> simp [hv]
  refine ⟨k,hk,?_,?_,h⟩
  · intro eq
    subst k; rw [at_u] at h; simp at h; omega
  · intro eq
    subst k; rw [at_v] at h; simp at h; omega

end Erdos77TripleEnergy

#print axioms Erdos77TripleEnergy.correlation_energy
#print axioms Erdos77TripleEnergy.triple_square_sum

#print axioms Erdos77TripleEnergy.distinct_third
