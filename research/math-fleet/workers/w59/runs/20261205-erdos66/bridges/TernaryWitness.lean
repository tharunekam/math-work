import TernarySupport
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Statistical logarithmic convergence and unbounded exceptional subsequences
for the same explicit set of nonnegative integers. -/

open AdditiveCombinatorics Finset Filter
open scoped Classical Topology

namespace Erdos66Certificates.BaseFour

/-- All-ones base-four word of length m. -/
def ones : ℕ → ℕ
  | 0 => 0
  | m+1 => 4 * ones m + 1

def binaryWords : ℕ → Finset ℕ
  | 0 => {0}
  | m+1 => ((binaryWords m).image fun a => 4*a) ∪
      ((binaryWords m).image fun a => 4*a+1)

theorem binary_card (m : ℕ) : (binaryWords m).card = 2^m := by
  induction m with
  | zero => simp [binaryWords]
  | succ m ih =>
    have h₀ : Function.Injective (fun a : ℕ => 4*a) := by
      intro x y he
      change 4*x=4*y at he
      omega
    have h₁ : Function.Injective (fun a : ℕ => 4*a+1) := by
      intro x y he
      change 4*x+1=4*y+1 at he
      omega
    have hd : Disjoint ((binaryWords m).image fun a => 4*a)
        ((binaryWords m).image fun a => 4*a+1) := by
      apply Finset.disjoint_left.mpr
      intro n hl hr
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hl
      obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hr
      change 4*x=n at hx
      change 4*y+1=n at hy
      omega
    rw [binaryWords, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ h₀,
      Finset.card_image_of_injective _ h₁, ih, pow_succ]
    omega

theorem reflect_word (m : ℕ) {a : ℕ} (ha : a ∈ binaryWords m) :
    a ≤ ones m ∧ Thin a ∧ Thin (ones m-a) := by
  induction m generalizing a with
  | zero =>
    have he : a=0 := Finset.mem_singleton.mp ha
    subst a
    exact ⟨le_rfl,Thin.zero,Thin.zero⟩
  | succ m ih =>
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := ih hx
      have he : 4*ones m+1-4*x=4*(ones m-x)+1 := by omega
      refine ⟨by change 4*x≤4*ones m+1; omega, ?_, ?_⟩
      · simpa only [Nat.add_zero] using Thin.digit h₂ 0 (by decide)
      · change Thin (4*ones m+1-4*x)
        rw [he]
        exact Thin.digit h₃ 1 (by decide)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := ih hx
      have he : 4*ones m+1-(4*x+1)=4*(ones m-x)+0 := by omega
      refine ⟨by change 4*x+1≤4*ones m+1; omega, Thin.digit h₂ 1 (by decide), ?_⟩
      change Thin (4*ones m+1-(4*x+1))
      rw [he]
      exact Thin.digit h₃ 0 (by decide)

/-- A reflected pair for every binary word at a single ordinary-integer row. -/
theorem spikes (m : ℕ) : 2^m ≤ sumRep S (ones m) := by
  classical
  let f := fun a : ℕ => (a, ones m-a)
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  rw [← binary_card, ← Finset.card_image_of_injective (binaryWords m) hi, sumRep_def]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hle,h₁,h₂⟩ := reflect_word m hx
  exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
    (by change x+(ones m-x)=ones m; omega), Or.inl h₁, Or.inl h₂⟩

private theorem ones_bounds (m : ℕ) : m ≤ ones m ∧ ones m < 4^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [ones, pow_succ]
    omega

private theorem square_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 4 ≤ m
    · have hh := ih h
      have hx : 2*m+1 ≤ m*m := by nlinarith [Nat.mul_le_mul_right m h]
      rw [pow_succ]
      nlinarith
    · have he : m=3 := by omega
      subst m
      decide

/-- Arbitrarily large multiples of the logarithmic scale occur arbitrarily far out. -/
theorem arbitrarily_large_spikes (C N : ℕ) :
    ∃ n ≥ N, C*(Nat.log 4 n+1) ≤ sumRep S n := by
  let m := max 4 (max C N)
  have hm : 4 ≤ m := le_max_left _ _
  have hC : C ≤ m := (le_max_left C N).trans (le_max_right _ _)
  have hN : N ≤ m := (le_max_right C N).trans (le_max_right _ _)
  obtain ⟨hlo,hhi⟩ := ones_bounds m
  have hn : ones m ≠ 0 := by omega
  have hlog : Nat.log 4 (ones m) < m :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 4) hn).2 hhi
  exact ⟨ones m, hN.trans hlo, (Nat.mul_le_mul hC (by omega : Nat.log 4 (ones m)+1 ≤ m)).trans
    ((square_le_two_pow m hm).trans (spikes m))⟩

/-- Normalizing the exact staircase by the natural logarithm gives a nonzero limit. -/
theorem staircase_limit :
    Tendsto (fun n : ℕ => (2*((Nat.log 4 n : ℕ):ℝ)+2)/Real.log n)
      atTop (𝓝 (2/Real.log 4)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herror : Tendsto (fun n : ℕ => (2:ℝ)/Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp herror) ε hε, eventually_ge_atTop (2 : ℕ)]
    with n herr hn
  let k := Nat.log 4 n
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hL := Real.log_pos hnR
  have hB : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hp : (4:ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 4 (by omega : n≠0)
  have hq : (n:ℝ) ≤ 4^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).le
  have lo : (k:ℝ)*Real.log 4 ≤ Real.log n := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hp
  have hi : Real.log n ≤ ((k:ℝ)+1)*Real.log 4 := by
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using Real.log_le_log (lt_trans zero_lt_one hnR) hq
  have hleft : 2/Real.log 4 ≤ (2*(k:ℝ)+2)/Real.log n :=
    (div_le_div_iff₀ hB hL).mpr (by linarith)
  have hright : (2*(k:ℝ)+2)/Real.log n - 2/Real.log 4 ≤ 2/Real.log n := by
    have hmain : 2*(k:ℝ)/Real.log n ≤ 2/Real.log 4 :=
      (div_le_div_iff₀ hL hB).mpr (by linarith)
    calc
      _ = (2*(k:ℝ)/Real.log n - 2/Real.log 4) + 2/Real.log n := by ring
      _ ≤ 0 + 2/Real.log n := add_le_add_right (sub_nonpos.mpr hmain) _
      _ = _ := zero_add _
  have hε' : (2:ℝ)/Real.log n < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)/Real.log n)] using herr
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleft)]
  exact hright.trans_lt hε'

/-- The registered logarithmic limit on the density-one set of exact rows. -/
theorem logarithmic_limit_on_exact_rows :
    Tendsto (fun n : ℕ => (sumRep S n : ℝ)/Real.log n)
      (atTop ⊓ Filter.principal {n | sumRep S n = 2*(Nat.log 4 n+1)})
      (𝓝 (2/Real.log 4)) := by
  apply (staircase_limit.mono_left inf_le_left).congr'
  have hrows : ∀ᶠ n : ℕ in atTop ⊓ Filter.principal {n | sumRep S n = 2*(Nat.log 4 n+1)},
      sumRep S n = 2*(Nat.log 4 n+1) := Filter.mem_inf_of_right (by exact Set.Subset.rfl)
  filter_upwards [hrows] with n hn
  rw [hn]
  push_cast
  ring

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.spikes
#print axioms Erdos66Certificates.BaseFour.arbitrarily_large_spikes
#print axioms Erdos66Certificates.BaseFour.logarithmic_limit_on_exact_rows
