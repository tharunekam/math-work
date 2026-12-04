import DeficitGoodCells
import DeficitShellSeparation
import PositiveProgression

/-! Strict sign density for the original alternating-divisor and Euler-totient inequality. -/

namespace A382837Density

open Finset Filter A071324.Density A071324.PrimeShell
open scoped Topology BigOperators

theorem deficit_removesMass (t : ℝ) :
    RemovesMass deficit t (squareBand t) (squareBandMean t) := by
  classical
  apply removesMass_of_selected_family
  intro ε hε
  obtain ⟨R₁,R,hR₁,hR,hblocks⟩ := exists_two_blocks_small_avoidance (show 0 < ε/4 by positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt ((16:ℝ)/ε)
  have hCr : (0:ℝ) < C := lt_trans (by positivity : 0 < (16:ℝ)/ε) hC
  have hCp : 0 < C := by exact_mod_cast hCr
  have hsmall : (4:ℝ)/C ≤ ε/4 := by
    apply (div_le_iff₀ hCr).mpr
    have h := (div_lt_iff₀ hε).mp hC
    linarith
  let M := 128*R
  let w := Real.exp (-2*(2*((C+1:ℕ):ℝ)+1+(M:ℝ)))
  have hw : 0 < w := Real.exp_pos _
  have hRpos : 0 < R := by omega
  have hM : 1 ≤ M := by dsimp [M]; omega
  refine ⟨(w/2)*(ε/2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop R] with i hRi
  intro hband
  let Y := squareLevel i
  let U := Y^(C+1)
  have hj : 2 ≤ squareIndex i := by unfold squareIndex; omega
  have hjY : squareIndex i ≤ Y := by
    change squareIndex i ≤ (squareIndex i)^2
    rw [pow_two]
    simpa only [mul_one] using Nat.mul_le_mul_left (squareIndex i) (show 1 ≤ squareIndex i by omega)
  have hY := hj.trans hjY
  have hRY : R ≤ Y := le_trans (show R ≤ squareIndex i by unfold squareIndex; omega) hjY
  have hYpos : 0 < Y := by omega
  have hpow := pow_pos hYpos C
  have hYU : Y ≤ U := by
    change Y ≤ Y^(C+1)
    rw [pow_succ]
    simpa only [one_mul] using Nat.mul_le_mul_right Y (show 1 ≤ Y^C from hpow)
  have hSU : Y^C ≤ U := by
    change Y^C ≤ Y^(C+1)
    rw [pow_succ]
    simpa only [mul_one] using Nat.mul_le_mul_left (Y^C) (show 1 ≤ Y from hYpos)
  obtain ⟨V,hUV,hhalf,_hcap,hweight⟩ := exists_shell_with_multiplier Y C M hY hM
  let Z := M*V
  change U < V at hUV
  change (1:ℝ)/2 ≤ reciprocalMass U V at hhalf
  change w ≤ emptyShellWeight Y Z at hweight
  have hV : 0 < V := by omega
  have hVZ : V ≤ Z := by simpa only [Z,one_mul] using Nat.mul_le_mul_right V hM
  have hYZ := hYU.trans (hUV.le.trans hVZ)
  have hZ := hV.trans_le hVZ
  let δ := deficitArmGap R V / 4
  have hδ : 0 < δ := div_pos (deficitArmGap_pos hRpos hV) (by norm_num)
  let I := deficitGood t i C R
  let G := inValuationCell Y
  let g := fun S => periodMean (G S) (valuationCellModulus Y S)
  have hmass : ε/2 ≤ ∑ S ∈ I,g S := by
    have hl := sum_deficitGoodMeans_ge (t := t) (ε := ε) (i := i) (C := C) (R₁ := R₁) (R := R) hY hCp hsmall hR.le hRY hblocks
    change squareBandMean t i - ε/2 ≤ ∑ S ∈ I,g S at hl
    linarith
  have hchoose (S : ℕ) (hs : S ∈ I) : ∃ arm : Bool, ∀ n, 0 < n →
      smoothPart Y n = S → selectedShellAt arm Y U V Z n →
      |deficit n-t| < δ → δ ≤ 2/(Z:ℝ) + primeTail Z n := by
    obtain ⟨hS,hsz,_,_,a,b,ha,hb,hab,hbR,had,hbd⟩ := mem_deficitGood.mp hs
    exact choose_deficit_arm hS hYU (hsz.trans hSU) hUV.le hVZ ha hb hab hbR had hbd t
  let arm (S : ℕ) : Bool := if hs : S ∈ I then (hchoose S hs).choose else true
  let F := fun S n => G S n ∧ selectedShellAt (arm S) Y U V Z n
  let e := fun S => g S * armWeightAt (arm S) Y U V Z
  have hF (S : ℕ) : Tendsto (freq (F S)) atTop (𝓝 (e S)) :=
    tendsto_selectedShellAt_cell (arm S) Y U V Z S hYU hVZ
  have hdis : DisjointOnPos I F :=
    fun S hs T ht hne n hn ha hb => deficitGood_disjoint t i C R S hs T ht hne n hn ha.1 hb.1
  have hsum : (w/2)*(ε/2) ≤ ∑ S ∈ I,e S := by
    calc
      _ ≤ (w/2)*(∑ S ∈ I,g S) := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = ∑ S ∈ I,(w/2)*g S := Finset.mul_sum _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro S _
        have hg : 0 ≤ g S := by dsimp [g,periodMean]; positivity
        have hfactor : w/2 ≤ armWeightAt (arm S) Y U V Z :=
          (show w/2 ≤ emptyShellWeight Y Z/2 by linarith).trans
            (half_weight_le_armWeightAt (arm S) Y U V Z hhalf)
        change (w/2)*g S ≤ g S*armWeightAt (arm S) Y U V Z
        rw [mul_comm (w/2)]
        exact mul_le_mul_of_nonneg_left hfactor hg
  have hepos : 0 < ∑ S ∈ I,e S := lt_of_lt_of_le (by positivity) hsum
  refine ⟨finiteUnion I F,∑ S ∈ I,e S,δ,hsum,hδ,
    tendsto_freq_finiteUnion I F e hdis (fun S _ => hF S),?_,?_⟩
  · rintro n hn ⟨S,hS,hcell,harm⟩
    exact deficit_cell_subset hS hn hcell
  · apply eventually_selectedUnion_bad_le_half I F e (fun n => |deficit n-t| < δ) hdis hepos
    intro S hS u hu
    let m := selectedCellPeriod Y S Z
    have hm : 0 < m := selectedCellPeriod_pos Y S Z
    have hper : Function.Periodic (F S) m :=
      selectedShellAt_cell_periodic (arm S) Y U V Z S hYU hVZ
    have heq : periodMean (F S) m = e S :=
      tendsto_nhds_unique (tendsto_freq_periodic hm hper) (hF S)
    have hsupport (p : ℕ) (hp : p.Prime) (hzp : Z < p) : m.Coprime p :=
      selectedCellPeriod_coprime hYZ hp hzp
    have hsep : ∀ n, 0 < n → smoothPart Y n = S → selectedShellAt (arm S) Y U V Z n →
        |deficit n-t| < δ → δ ≤ 2/(Z:ℝ) + primeTail Z n := by
      simpa only [arm,dif_pos hS] using (hchoose S hS).choose_spec
    have herr (n : ℕ) (hn : 0 < n) (hFn : F S n) (hnear : |deficit n-t| < δ) :
        δ ≤ 2/(Z:ℝ) + primeTail Z n := by
      have hfixed := (mem_deficitGood.mp hS).2.2.1
      exact hsep n hn ((smoothPart_eq_iff_cell hn hfixed).mpr hFn.1) hFn.2 hnear
    have htail := eventually_freq_conditional_tail_bad_le (F := F S) (E := fun n => |deficit n-t| < δ)
      (K := 2/(Z:ℝ)) (b := δ) hm hZ (by positivity) hδ hper hsupport herr u hu
    have hratio : (2/(Z:ℝ)+1/(Z:ℝ))/δ = (3:ℝ)/16 := deficit_bad_fraction hRpos hV
    have hcoef : e S * (2/(Z:ℝ)+1/(Z:ℝ))/δ = (3:ℝ)/16 * e S := by
      rw [mul_div_assoc,hratio,mul_comm]
    simpa only [heq,hcoef] using htail

theorem density_exists : DensityExists :=
  densityExists_of_deficit_removal (deficit_removesMass 0)

/-- The natural density conjectured in the OEIS comment is strictly positive. -/
theorem positive_density_exists : ∃ d : ℝ, 0 < d ∧ Tendsto frequency atTop (𝓝 d) :=
  positive_density_of_exists density_exists

end A382837Density
