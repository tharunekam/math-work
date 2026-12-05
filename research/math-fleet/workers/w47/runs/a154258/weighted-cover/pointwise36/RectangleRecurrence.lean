import Mathlib.Tactic.Ring

namespace FibonacciCover.RectangleTransfer

private theorem constant_of_three {A : Type*} (u : ℕ → A) (x : A)
    (step : ∀ i, u i = x → u (i+1) = x → u (i+2) = x → u (i+3) = x)
    (h0 : u 0 = x) (h1 : u 1 = x) (h2 : u 2 = x) : ∀ i, u i = x := by
  have triples : ∀ i, u i = x ∧ u (i+1) = x ∧ u (i+2) = x := by
    intro i
    induction i with
    | zero => exact ⟨h0, h1, h2⟩
    | succ i ih => exact ⟨ih.2.1, ih.2.2, step i ih.1 ih.2.1 ih.2.2⟩
  exact fun i => (triples i).1

theorem coordinate_recurrence {A : Type*} [CommRing A] (a b c d : A)
    (det : a*d - b*c = 1) (u v : ℕ → A)
    (hu : ∀ i, u (i+1) = a*u i + b*v i)
    (hv : ∀ i, v (i+1) = c*u i + d*v i) (i : ℕ) :
    u (i+2) = (a+d)*u (i+1) - u i := by
  calc
    u (i+2) = a*(a*u i+b*v i) + b*(c*u i+d*v i) := by
      rw [hu (i+1), hu i, hv i]
    _ = (a+d)*(a*u i+b*v i) - (a*d-b*c)*u i := by ring
    _ = (a+d)*u (i+1) - u i := by rw [det, one_mul, hu i]

theorem constant_coordinates {A : Type*} [CommRing A] (u : ℕ → A) (L x : A)
    (rec : ∀ i, u (i+2) = L*u (i+1) - u i)
    (h0 : u 0 = x) (h1 : u 1 = x) (h2 : u 2 = x) : ∀ i, u i = x := by
  apply constant_of_three u x ?_ h0 h1 h2
  intro i hi hj hk
  calc
    u (i+3) = (L+1)*u (i+2) - (L+1)*u (i+1) + u i := by
      rw [rec (i+1), rec i]
      ring
    _ = x := by rw [hi, hj, hk]; ring

theorem constant_squared_coordinates {A : Type*} [CommRing A] (v : ℕ → A) (L y : A)
    (rec : ∀ i, v (i+2) = L*v (i+1) - v i)
    (h0 : v 0 ^ 2 = y) (h1 : v 1 ^ 2 = y) (h2 : v 2 ^ 2 = y) :
    ∀ i, v i ^ 2 = y := by
  apply constant_of_three (fun i => v i ^ 2) y ?_ h0 h1 h2
  intro i hi hj hk
  change v i ^ 2 = y at hi
  change v (i+1) ^ 2 = y at hj
  change v (i+2) ^ 2 = y at hk
  calc
    v (i+3) ^ 2 = (L^2-1)*v (i+2)^2 - (L^2-1)*v (i+1)^2 + v i^2 := by
      rw [rec (i+1), rec i]
      ring
    _ = y := by rw [hi, hj, hk]; ring

/-- In a single residue pair for a common even period, five cross-arm values
control all forward indices. Each coordinate may have its own recurrence. -/
theorem five_arms {A : Type*} [CommRing A] (u v : ℕ → A) (L M c : A)
    (ru : ∀ i, u (i+2) = L*u (i+1) - u i)
    (rv : ∀ i, v (i+2) = M*v (i+1) - v i)
    (h00 : u 0 + v 0^2 = c)
    (h10 : u 1 + v 0^2 = c) (h20 : u 2 + v 0^2 = c)
    (h01 : u 0 + v 1^2 = c) (h02 : u 0 + v 2^2 = c) :
    ∀ i j, u i + v j^2 = c := by
  have hu := constant_coordinates u L (u 0) ru rfl
    (add_right_cancel (h10.trans h00.symm)) (add_right_cancel (h20.trans h00.symm))
  have hv := constant_squared_coordinates v M (v 0^2) rv rfl
    (add_left_cancel (h01.trans h00.symm)) (add_left_cancel (h02.trans h00.symm))
  intro i j
  rw [hu i, hv j]
  exact h00

end FibonacciCover.RectangleTransfer

#print axioms FibonacciCover.RectangleTransfer.coordinate_recurrence
#print axioms FibonacciCover.RectangleTransfer.constant_coordinates
#print axioms FibonacciCover.RectangleTransfer.constant_squared_coordinates
#print axioms FibonacciCover.RectangleTransfer.five_arms
