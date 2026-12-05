import W69SquareModuli
import W69SiftedDensity
import W69Polylog

/-! # Erdős 1191(i) for Sidon sets of perfect squares -/

namespace Erdos1191Research

open Filter Topology

/-- The registered critical liminf vanishes for Sidon subsets of the squares,
and still vanishes after allowing finitely many nonsquares. -/
theorem critical_liminf_of_eventually_square_sidon (A : Set ℕ) (hs : IsSidon A)
    (hsquare : ∃ T : ℕ, ∀ x ∈ A, T ≤ x → IsSquare x) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop = 0 := by
  classical
  by_cases hfin : A.Finite
  · apply Tendsto.liminf_eq
    apply W69Polylog.critical_tendsto_of_log_bound A (A.ncard : ℝ) 0
    apply Eventually.of_forall
    intro n
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_left : A ∩ Set.Icc 1 n ⊆ A) hfin
  · apply critical_liminf_of_sparse_residues A hfin hs
    intro C
    obtain ⟨T,hT⟩ := hsquare
    obtain ⟨m,hm,hsmall⟩ := exists_sparse_square_modulus C
    refine ⟨m, hm, squareResidues m, hsmall, T, ?_⟩
    intro x hx hlarge
    obtain ⟨r,hr⟩ := hT x hx hlarge
    rw [hr]
    exact square_mod_mem hm r

/-- Erdős 1191(i) restricted to an arbitrary Sidon set of squares. -/
theorem critical_liminf_of_square_sidon (A : Set ℕ) (hs : IsSidon A)
    (hsquare : ∀ x ∈ A, IsSquare x) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop = 0 :=
  critical_liminf_of_eventually_square_sidon A hs ⟨0, fun x hx _ => hsquare x hx⟩

end Erdos1191Research
