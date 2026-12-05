import SingerTerminalBound

/-! A strict quantitative spacing theorem for an actual cyclic Sidon finset. -/

open MeasureTheory

namespace W91.FiniteSidonSpacing

open W91.SingerCyclicLags W91.SingerSmoothedLags W91.SingerCyclicDeficit
open W91.SingerCumulativeLags W91.SingerOneGap W91.SingerScoreEnvelope
open W91.SingerTerminalBound

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- For ordered labels, the putative small maximum gap contradicts the
nonnegative ten-phase Gram score of their actual smoothed distributions. -/
theorem ordered_gap {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (hS : IsSidon (Set.range p)) (hsize : M ≤ k^2)
    (hn : ((k:ℝ)/M)/2 ≤ noise) :
    ∃ i, 3/2+(1/10000:ℝ) < rawGap p i := by
  by_contra! hg
  let W (j : ℕ) := ∫ x in (0:ℝ)..16, |D p j x|
  let α := oneGapDeficit p
  have hc := actual_one_gap hp (show 1 < k by omega) hS hsize hn hg
  have hw (j : ℕ) : 0 ≤ W j :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => abs_nonneg _)
  have hfirst : W 1 ≤ 2*excess := first_l1 hp hk hS hsize hn hg
  have hneg := upperScore_negative W α hw hc.deficit_nonneg hc.deficit_le hfirst
    (fun n h => later_l1 hp hk hS hsize hn hg n h)
  exact (not_lt_of_ge (actual_upperScore_nonneg hp hk hS hsize hn hg)) hneg

/-- Every sufficiently dense cyclic Sidon finset with mean lattice spacing
at least ten million has a gap strictly larger than 1.5001 times its mean. -/
theorem finite_sidon_gap (S : Finset (ZMod M)) (hcard : S.card=k)
    (hS : IsSidon (S : Set (ZMod M))) (hk : 9 < k) (hsize : M ≤ k^2)
    (hmean : 10000000*k ≤ M) :
    ∃ p : ZMod k → ZMod M, ordered p ∧ Set.range p=(S : Set (ZMod M)) ∧
      ∃ i : ZMod k, 15001*M < 10000*k*distance p i 1 := by
  obtain ⟨p,hp,he⟩ := exists_ordered_labels S hcard
  have hsidon : IsSidon (Set.range p) := he.symm ▸ hS
  have hM : (0:ℝ)<M := by exact_mod_cast (NeZero.pos M)
  have hm : (10000000:ℝ)*(k:ℝ) ≤ (M:ℝ) := by exact_mod_cast hmean
  have hn : ((k:ℝ)/M)/2 ≤ noise := by
    unfold noise
    apply (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
    apply (div_le_iff₀ hM).mpr
    linarith only [hm]
  obtain ⟨i,hi⟩ := ordered_gap hp hk hsidon hsize hn
  refine ⟨p,hp,he,i,?_⟩
  have hratio : 3/2+(1/10000:ℝ) < ((k:ℝ)*(distance p i 1:ℝ))/M := by
    calc
      _ < ((k:ℝ)/M)*(distance p i 1:ℝ) := hi
      _ = _ := by ring
  have hscaled := (lt_div_iff₀ hM).mp hratio
  have hbound : (15001:ℝ)*(M:ℝ) < 10000*(k:ℝ)*(distance p i 1:ℝ) := by
    linarith only [hscaled]
  exact_mod_cast hbound

end W91.FiniteSidonSpacing
