prelude
import Init.Omega

namespace FourPointLines

/-- The exact numerical consequence of Geis's lower bound on triple vertices
in the equality case of Melchior's inequality. -/
theorem real_spectrum_gap {q t₂ t₃ t₄ : Nat}
    (pairs : q = 2*t₂ + 6*t₃ + 12*t₄)
    (melchior : t₄ + 3 ≤ t₂)
    (simplicial : t₂ = t₄ + 3 → 4 ≤ t₃) :
    14*t₄ + 8 ≤ q := by
  by_cases eq : t₂ = t₄ + 3
  · have ht := simplicial eq
    omega
  · omega

/-- When equality in Melchior forces simpliciality, the triple vertices
impose the stronger numerical loss of 30 in the doubled pair count. -/
theorem simplicial_spectrum_gap {q t₂ t₃ t₄ : Nat}
    (pairs : q = 2*t₂ + 6*t₃ + 12*t₄)
    (melchior_eq : t₂ = t₄ + 3) (triples : 4 ≤ t₃) :
    14*t₄ + 30 ≤ q := by omega

#print axioms real_spectrum_gap
#print axioms simplicial_spectrum_gap
end FourPointLines
