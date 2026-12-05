import C4CanonicalDegreeBridge

/-! Signature and axiom checks for C4CanonicalDegreeBridge. -/

open SimpleGraph

example : OMA.R_Erdos159_erdos_159_R2.H1 →
    ∃ (c : ℝ) (_ : 0 < c) (C : ℝ), ∀ n : ℕ, 1 ≤ n →
      (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2-c) :=
  Erdos159CanonicalNormalization.root_of_canonical_low

example : OMA.R_Erdos159_erdos_159_R2.H2 →
    ∃ (c : ℝ) (_ : 0 < c) (C : ℝ), ∀ n : ℕ, 1 ≤ n →
      (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2-c) :=
  Erdos159CanonicalNormalization.root_of_canonical_high

example : OMA.R_Erdos159_erdos_159_R2.H1 ↔ OMA.R_Erdos159_erdos_159_R2.H2 :=
  Erdos159CanonicalNormalization.canonical_degree_cases_iff

#print axioms Erdos159CanonicalNormalization.root_of_canonical_low
#print axioms Erdos159CanonicalNormalization.root_of_canonical_high
#print axioms Erdos159CanonicalNormalization.canonical_degree_cases_iff

example : OMA.R_Erdos159_erdos_159_R2.H1 ↔
    (∃ (c : ℝ) (_ : 0 < c) (C : ℝ), ∀ n : ℕ, 1 ≤ n →
      (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2-c)) :=
  Erdos159CanonicalNormalization.canonical_low_iff_root

example : OMA.R_Erdos159_erdos_159_R2.H2 ↔
    (∃ (c : ℝ) (_ : 0 < c) (C : ℝ), ∀ n : ℕ, 1 ≤ n →
      (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2-c)) :=
  Erdos159CanonicalNormalization.canonical_high_iff_root

#print axioms Erdos159CanonicalNormalization.canonical_low_iff_root
#print axioms Erdos159CanonicalNormalization.canonical_high_iff_root
