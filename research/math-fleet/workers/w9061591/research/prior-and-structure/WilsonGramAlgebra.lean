import WilsonQuarticRank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Basic

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Maxwell
open scoped InnerProductSpace

noncomputable def squareGram {g : GaugeGroup} (B : Coordinates g) (i : Fin 6) : B.Pol :=
  gram B (axes i).val.1 (axes i).val.2 (axes i).val.1 (axes i).val.2
    (0 : Fin 0 → Spacetime) (0 : Fin 0 → Spacetime)

theorem squareGram_mem {g : GaugeGroup} (B : Coordinates g) (i : Fin 6) :
    squareGram B i ∈ sector B 4 := gram_mem_sector B _ _ _ _ _ _

theorem squareGram_grid {g : GaugeGroup} (B : Coordinates g) (hg : g.IsSimple) (n : Fin 6 → ℕ) :
    ∃ A : B.Tower, ∀ i, B.eval A (squareGram B i) = (n i : ℂ) := by
  obtain ⟨x,hx⟩ := color_unit B hg
  obtain ⟨A,hA⟩ := realize_six B (fun i => Real.sqrt (n i : ℝ) • x)
  refine ⟨A,fun i => ?_⟩
  unfold squareGram
  rw [eval_gram,hA,real_inner_smul_left,real_inner_smul_right,hx,mul_one,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n i)]
  norm_cast

theorem squareGram_independent {g : GaugeGroup} (B : Coordinates g) (hg : g.IsSimple) :
    AlgebraicIndependent ℂ (squareGram B) := by
  intro p q h
  let S : Set ℂ := Set.range (fun n : ℕ => (n : ℂ))
  have infinite : S.Infinite := Set.infinite_range_of_injective Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => S) (fun _ => infinite)
  intro y hy
  have pre (i : Fin 6) : ∃ n : ℕ, (n : ℂ) = y i := hy i (Set.mem_univ i)
  choose n hn using pre
  obtain ⟨A,hA⟩ := squareGram_grid B hg n
  have he : (fun i => B.eval A (squareGram B i)) = y := funext fun i => (hA i).trans (hn i)
  have hh := congrArg (B.eval A) h
  rw [MvPolynomial.comp_aeval_apply,MvPolynomial.comp_aeval_apply,he] at hh
  exact hh

end W9061591.MaxwellSectors
