import Frozen

example : ¬ (type_of% @_root_.OMA.S_mo_387302.main) := @_root_.OMA.disproof

example : ¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ A L U : Matrix (Fin n) (Fin n) ℝ,
    A.transpose = -A →
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ < 1 →
    (∀ i j, i ≤ j → L i j = 0) → (∀ i j, j < i → U i j = 0) →
    L*(1+A)+(1+A)*U=1 →
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) L‖ +
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) U‖ ≤ C * Real.log n :=
  @_root_.OMA.disproof

#check @_root_.OMA.disproof
#print axioms _root_.OMA.disproof
