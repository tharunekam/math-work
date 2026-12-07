import Good
import ThreeRegularity

namespace E138Regularity

/-- The three-term Fourier estimate uses the same norm and empirical density as the
uniform local statement for arbitrary progression length. -/
theorem good_of_regularAtThree {χ : ℕ → Fin 2} {M : ℕ}
    (h : OrderTwo.RegularAtThree χ M) : Good 3 χ M := by
  obtain ⟨P, hp, hlo, hhi, hsize, hcube⟩ := h
  refine ⟨P, hp, hlo, hhi, hsize, ?_⟩
  have hs : order 3 = 2 := by decide
  have htol : tolerance 3 = 1 / (2 : ℝ)^21 := by norm_num [tolerance]
  rw [hs, htol]
  exact hcube

/-- The local uniformity window for k = 3 in the common interface. -/
theorem good_three (χ : ℕ → Fin 2) :
    ∃ W : Window (2^(2^(2^(2^(2^(3+9)))))), Good 3 (W.colour χ) W.len := by
  obtain ⟨W, hW⟩ := OrderTwo.quantitative_three χ
  exact ⟨W, good_of_regularAtThree hW⟩

end E138Regularity
