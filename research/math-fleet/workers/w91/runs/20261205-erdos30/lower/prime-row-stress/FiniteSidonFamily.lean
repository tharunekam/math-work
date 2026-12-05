import FiniteSidonCrop006to013
import FiniteSidonCrop014to021
import FiniteSidonCrop022to029
import FiniteSidonCrop030to037
import FiniteSidonCrop038to045
import FiniteSidonCrop046to053
import FiniteSidonCrop054to061
import FiniteSidonCrop062to069
import FiniteSidonCrop070to077
import FiniteSidonCrop078to085
import FiniteSidonCrop086to093
import FiniteSidonCrop094to101
import FiniteSidonCrop102to109
import FiniteSidonCrop110to117
import FiniteSidonCrop118to125
import FiniteSidonCrop126to133
import FiniteSidonCrop134to141
import FiniteSidonCrop142to149
import FiniteSidonCrop150to157
import FiniteSidonCrop158to165
import FiniteSidonCrop166to173
import FiniteSidonCrop174to181
import FiniteSidonCrop182to189
import FiniteSidonCrop190to197
import FiniteSidonCrop198to199
import Mathlib.Data.Nat.Sqrt

namespace W91.FiniteSidonFamily

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

/-- Each of the 194 sizes has a certified integer Sidon ruler at the indicated endpoint. -/
theorem all_sizes (m : ℕ) (hl : 6 ≤ m) (hh : m ≤ 199) :
    m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by
  by_cases h13 : m ≤ 13
  · exact block6_13 m (by omega) h13
  by_cases h21 : m ≤ 21
  · exact block14_21 m (by omega) h21
  by_cases h29 : m ≤ 29
  · exact block22_29 m (by omega) h29
  by_cases h37 : m ≤ 37
  · exact block30_37 m (by omega) h37
  by_cases h45 : m ≤ 45
  · exact block38_45 m (by omega) h45
  by_cases h53 : m ≤ 53
  · exact block46_53 m (by omega) h53
  by_cases h61 : m ≤ 61
  · exact block54_61 m (by omega) h61
  by_cases h69 : m ≤ 69
  · exact block62_69 m (by omega) h69
  by_cases h77 : m ≤ 77
  · exact block70_77 m (by omega) h77
  by_cases h85 : m ≤ 85
  · exact block78_85 m (by omega) h85
  by_cases h93 : m ≤ 93
  · exact block86_93 m (by omega) h93
  by_cases h101 : m ≤ 101
  · exact block94_101 m (by omega) h101
  by_cases h109 : m ≤ 109
  · exact block102_109 m (by omega) h109
  by_cases h117 : m ≤ 117
  · exact block110_117 m (by omega) h117
  by_cases h125 : m ≤ 125
  · exact block118_125 m (by omega) h125
  by_cases h133 : m ≤ 133
  · exact block126_133 m (by omega) h133
  by_cases h141 : m ≤ 141
  · exact block134_141 m (by omega) h141
  by_cases h149 : m ≤ 149
  · exact block142_149 m (by omega) h149
  by_cases h157 : m ≤ 157
  · exact block150_157 m (by omega) h157
  by_cases h165 : m ≤ 165
  · exact block158_165 m (by omega) h165
  by_cases h173 : m ≤ 173
  · exact block166_173 m (by omega) h173
  by_cases h181 : m ≤ 181
  · exact block174_181 m (by omega) h181
  by_cases h189 : m ≤ 189
  · exact block182_189 m (by omega) h189
  by_cases h197 : m ≤ 197
  · exact block190_197 m (by omega) h197
  exact block198_199 m (by omega) hh

private theorem maxSidon_Icc_mono {M N : ℕ} (hmn : M ≤ N) :
    (Finset.Icc 1 M : Finset ℕ).maxSidonSubsetCard ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  classical
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S hS
  obtain ⟨hpow,hSsidon⟩ := Finset.mem_filter.mp hS
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hpow).trans ?_), hSsidon⟩
  intro a ha
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp ha
  exact Finset.mem_Icc.mpr ⟨hl, hr.trans hmn⟩

/-- Uniform lower bound for every one of the 39,576 interval lengths in the stated range. -/
theorem all_intervals (N : ℕ) (hl : 20 ≤ N) (hh : N ≤ 39595) :
    (N+5).sqrt + 1 ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  have s0 : 5 ≤ (N+5).sqrt := Nat.le_sqrt'.2 (show 25 ≤ N+5 by omega)
  have s1 : (N+5).sqrt < 199 := Nat.sqrt_lt'.2 (show N+5 < 39601 by omega)
  have hfit : (((N+5).sqrt+1-1)^2-5) ≤ N := by
    rw [Nat.add_sub_cancel]
    have hsq := Nat.sqrt_le' (N+5)
    omega
  exact (all_sizes ((N+5).sqrt+1) (by omega) (by omega)).trans (maxSidon_Icc_mono hfit)

end W91.FiniteSidonFamily
