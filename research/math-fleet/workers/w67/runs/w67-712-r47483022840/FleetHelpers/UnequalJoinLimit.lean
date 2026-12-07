import FleetHelpers.UnequalJoin
import FleetHelpers.Density
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FleetHelpers.UnequalJoin

open Filter Finset Asymptotics
open scoped Topology
open FleetHelpers.Erdos712

noncomputable def rate (r n : ℕ) : ℝ := (n : ℝ)^r / (r.factorial : ℝ)

def missingCount (n r k : ℕ) : ℕ := n.choose r - Hypergraph.cliqueExtremalNumber n r k

private theorem below_choose (n r k : ℕ) (hrk : r ≤ k) :
    Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
  obtain ⟨H,hu,_,hc⟩ := exists_cliqueExtremalNumber_family n hrk
  have sub : H ⊆ (univ : Finset (Fin n)).powersetCard r := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  simpa [hc] using card_le_card sub

theorem normalized_limit {k r : ℕ} {d : ℝ} (hrk : r ≤ k) (hd : HasDensity k r d) :
    Tendsto (fun n : ℕ => (missingCount n r k : ℝ) / rate r n) atTop (𝓝 (1-d)) := by
  have hz : ∀ᶠ n : ℕ in atTop, rate r n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_ne_zero (pow_ne_zero _ hp.ne') (Nat.cast_ne_zero.mpr r.factorial_ne_zero)
  have hc : Tendsto (fun n : ℕ => (n.choose r : ℝ) / rate r n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hz).mp (isEquivalent_choose r)
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hp := (h1.sub hd).mul hc
  rw [mul_one] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop r] with n hn
  have cne : (n.choose r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'
  change (1 - (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ)) * _ = _
  rw [missingCount,Nat.cast_sub (below_choose n r k hrk)]
  rw [← mul_div_assoc]
  congr 1
  field_simp <;> ring

theorem scaled_limit {k r q : ℕ} {d : ℝ} (hq : 0 < q) (hrk : r ≤ k) (hd : HasDensity k r d) :
    Tendsto (fun t : ℕ => (missingCount (q*t) r k : ℝ) / rate r t)
      atTop (𝓝 ((q : ℝ)^r * (1-d))) := by
  have cofinal : Tendsto (fun t : ℕ => q*t) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun b => ⟨b,fun t ht => ht.trans (by simpa using Nat.mul_le_mul_right t hq)⟩
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  apply (tendsto_const_nhds.mul ((normalized_limit hrk hd).comp cofinal)).congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  simp only [Function.comp_apply,rate,Nat.cast_mul,mul_pow]
  field_simp <;> ring

/-- Passing to the limit with orders a*t and b*t gives all positive rational proportions. -/
theorem rational_proportions {k l r a b : ℕ} {d e f : ℝ} (hk : r ≤ k) (hl : r ≤ l)
    (ha : 0 < a) (hb : 0 < b) (hk' : r ≤ k+l-1)
    (hd : HasDensity k r d) (he : HasDensity l r e) (hf : HasDensity (k+l-1) r f) :
    ((a+b : ℕ) : ℝ)^r * (1-f) ≤ (a : ℝ)^r * (1-d) + (b : ℝ)^r * (1-e) := by
  apply le_of_tendsto_of_tendsto (scaled_limit (show 0<a+b by omega) hk' hf)
    ((scaled_limit ha hk hd).add (scaled_limit hb hl he))
  apply Eventually.of_forall
  intro t
  change (missingCount ((a+b)*t) r (k+l-1) : ℝ) / rate r t ≤
    (missingCount (a*t) r k : ℝ) / rate r t + (missingCount (b*t) r l : ℝ) / rate r t
  rw [← add_div,Nat.add_mul]
  apply div_le_div_of_nonneg_right _ (by unfold rate; positivity)
  exact_mod_cast finite (m := a*t) (n := b*t) hk hl

end FleetHelpers.UnequalJoin
