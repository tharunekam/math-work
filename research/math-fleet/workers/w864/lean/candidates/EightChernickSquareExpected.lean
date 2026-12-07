import OMAStatements.S_mse_3336724

def W864Expected : Prop := ∀ t k : ℕ, 0 < t →
  (96 * t + 1) * (192 * t + 1) * (288 * t + 1) * (576 * t + 1) * (1152 * t + 1) * (2304 * t + 1) * (4608 * t + 1) * (9216 * t + 1) ≠ k ^ 2 + 1
