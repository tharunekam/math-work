import Mo393297.FullProof

open MeasureTheory Set

example :
    ∃ (y v : ℝ → ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => y p.1 p.2) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => v p.1 p.2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, ∀ x ∈ Ioo (0 : ℝ) 1,
        deriv (fun s => y s x) t + deriv (y t) x = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, y t 0 = 2 * v t 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, y 0 x = 0) ∧
      ∀ M > 0, (1 / 2 : ℝ) * (_root_.OMA.S_mo_393297.timeLInfSpaceL2 v + M * _root_.OMA.S_mo_393297.boundaryL2 v) <
        _root_.OMA.S_mo_393297.timeLInfSpaceL2 y + M * _root_.OMA.S_mo_393297.boundaryL2 y := _root_.OMA.solution

example : type_of% @_root_.OMA.S_mo_393297.main := _root_.OMA.solution

#print axioms _root_.OMA.solution
