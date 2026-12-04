import GoodCells
import ActualShellSeparation
import ShellBounds
import ShellCounts
import MedianAssembly

/-! The arithmetic lower bound for the excluded fraction of a canonical cutoff band. -/

open Filter
open scoped Topology BigOperators

namespace A071324

open Density PrimeShell

/-- This result has no shell, distribution, or density assumptions. -/
theorem canonical_bandExclusion :
    BandExclusion normalizedValue canonicalBand canonicalBandMean := by
  classical
  apply bandExclusion_of_finite_cells
  intro t ε hε
  obtain ⟨C, hC⟩ := exists_nat_gt ((8 : ℝ) / ε)
  have hCr : (0 : ℝ) < C := lt_trans (by positivity : 0 < (8 : ℝ) / ε) hC
  have hCp : 0 < C := by exact_mod_cast hCr
  have hbad : (4 : ℝ) / C < ε / 2 := by
    have h8 := (div_lt_iff₀ hε).mp hC
    apply (div_lt_iff₀ hCr).mpr
    nlinarith
  let w₀ : ℝ := Real.exp (-2 * (2 * ((C+1 : ℕ) : ℝ) + 33))
  have hw₀ : 0 < w₀ := Real.exp_pos _
  refine ⟨w₀ / 2, by positivity, ?_⟩
  intro i hband
  let Y := canonicalLevel i
  let U := Y ^ (C+1)
  have hY : 2 ≤ Y := by dsimp [Y, canonicalLevel]; omega
  have hYpos : 0 < Y := by omega
  have hpow : 0 < Y ^ C := pow_pos hYpos _
  have hYU : Y ≤ U := by
    change Y ≤ Y ^ (C+1)
    rw [pow_succ]
    simpa only [one_mul] using (Nat.mul_le_mul_right Y (show 1 ≤ Y^C from hpow))
  have hsmallU : Y ^ C ≤ U := by
    change Y ^ C ≤ Y ^ (C+1)
    rw [pow_succ]
    simpa only [mul_one] using (Nat.mul_le_mul_left (Y^C) (show 1 ≤ Y by omega))
  obtain ⟨V, hUV, hhalf, _hone, hweight⟩ := exists_shell_with_weight Y C hY
  change U < V at hUV
  change (1 : ℝ) / 2 ≤ reciprocalMass U V at hhalf
  change w₀ ≤ emptyShellWeight Y (32 * V) at hweight
  have hV : 0 < V := by omega
  let Test := fun x : ℝ => |x - t| ≤ 2 * canonicalRadius i
  let I := goodIndices Y C Test
  let G := inValuationCell Y
  let g := fun S => periodMean (G S) (valuationCellModulus Y S)
  have hchoose (S : ℕ) (hs : S ∈ I) : ∃ b : Bool, ∀ n, 0 < n → smoothPart Y n = S →
      selectedShell b Y U V n → cutoff Y n = cutoff Y S ∧
      3 * shellUnit V ≤ |normalizedValue n - t| := by
    obtain ⟨hspos, hsb, _, _⟩ := mem_goodIndices.mp hs
    exact actual_shell_separation hV hspos hYU (hsb.trans hsmallU) t
  let arm (S : ℕ) : Bool := if hs : S ∈ I then (hchoose S hs).choose else true
  have hsep (S : ℕ) (hs : S ∈ I) : ∀ n, 0 < n → smoothPart Y n = S →
      selectedShell (arm S) Y U V n → cutoff Y n = cutoff Y S ∧
      3 * shellUnit V ≤ |normalizedValue n - t| := by
    simpa only [arm, dif_pos hs] using (hchoose S hs).choose_spec
  let E := fun S n => G S n ∧ selectedShell (arm S) Y U V n
  let e := fun S => g S * armWeight (arm S) Y U V
  refine ⟨I, G, E, g, e, 3 * shellUnit V, mul_pos (by norm_num) (shellUnit_pos hV),
    ?_, goodCells_disjoint Y C Test, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum := sum_good_periodMeans_ge Y C Test hY hCp
    change canonicalBandMean t i - 4 / (C : ℝ) ≤ ∑ S ∈ I, g S at hsum
    linarith
  · intro S _
    exact tendsto_freq_valuationCell Y S
  · intro S _
    exact tendsto_selectedShell_cell (arm S) Y U V S hYU
  · intro S _
    have hg : 0 ≤ g S := by dsimp [g, periodMean]; positivity
    have hw : 0 ≤ emptyShellWeight Y (32*V) := hw₀.le.trans hweight
    have hfactor : (1 : ℝ) / 2 ≤ (if arm S then (1 : ℝ) else reciprocalMass U V) := by
      split
      · norm_num
      · exact hhalf
    have he : e S = (g S * emptyShellWeight Y (32 * V)) *
        (if arm S then (1 : ℝ) else reciprocalMass U V) := by
      cases h : arm S <;> simp [e, armWeight, h, mul_assoc]
    calc
      w₀ / 2 * g S = (g S * w₀) * ((1 : ℝ) / 2) := by ring
      _ ≤ (g S * emptyShellWeight Y (32*V)) * ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hg) (by norm_num)
      _ ≤ (g S * emptyShellWeight Y (32 * V)) *
          (if arm S then (1 : ℝ) else reciprocalMass U V) :=
        mul_le_mul_of_nonneg_left hfactor (mul_nonneg hg hw)
      _ = e S := he.symm
  · intro S hs n hn hG
    exact goodCell_subset_band hs hn hG
  · intro S hs n hn hE
    have hfixed : smoothPart Y S = S := (mem_goodIndices.mp hs).2.2.1
    have hsmooth := (smoothPart_eq_iff_cell hn hfixed).mpr hE.1
    exact ⟨hE.1, (hsep S hs n hn hsmooth hE.2).2⟩

end A071324
