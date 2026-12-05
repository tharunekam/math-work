import FleetHelpers.BalancedJoin
import FleetHelpers.Convergence

namespace FleetHelpers.BalancedJoin

open Finset Filter FleetHelpers.Erdos712
open scoped Topology

theorem missing_ratio {n r k : ℕ} (hn : r ≤ n) :
    1 - edgeDensity n k r =
      ((n.choose r - Hypergraph.cliqueExtremalNumber n r k : ℕ) : ℝ)/(n.choose r : ℝ) := by
  rw [Nat.cast_sub (extremal_le_choose n r k)]
  unfold edgeDensity
  have den : (n.choose r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'
  field_simp

theorem finite_ratio {q n r k : ℕ} (hq : 0 < q) (hr : 2 ≤ r) (hrk : r ≤ k) (hn : r ≤ n) :
    (q : ℝ)^(r-1)*(1-edgeDensity (q*n) (q*(k-1)+1) r) ≤ 1-edgeDensity n k r := by
  let A := (q*n).choose r - Hypergraph.cliqueExtremalNumber (q*n) r (q*(k-1)+1)
  let B := n.choose r - Hypergraph.cliqueExtremalNumber n r k
  have comp : A ≤ q*B := finite hrk
  have pow_eq : q^(r-1)*q = q^r := by
    rw [← pow_succ, show r-1+1=r by omega]
  have scaled : q^(r-1)*A*n.choose r ≤ B*(q*n).choose r := calc
    _ ≤ q^(r-1)*(q*B)*n.choose r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ comp)
    _ = B*(q^r*n.choose r) := by rw [← pow_eq]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left B (Nonmonochromatic.choose_scale hr)
  have hqn : r ≤ q*n := hn.trans (by simpa using Nat.mul_le_mul_right n hq)
  have large : (0 : ℝ) < ((q*n).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hqn)
  have small : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [missing_ratio hqn, missing_ratio hn]
  change (q : ℝ)^(r-1)*((A : ℝ)/_) ≤ (B : ℝ)/_
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ large small).mpr
  exact_mod_cast scaled

theorem limit {q r k : ℕ} {d e : ℝ} (hq : 0 < q) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hd : HasDensity k r d) (he : HasDensity (q*(k-1)+1) r e) :
    (q : ℝ)^(r-1)*(1-e) ≤ 1-d := by
  have cofinal : Tendsto (fun n : ℕ => q*n) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun b => ⟨b,fun n hn => hn.trans (by simpa using Nat.mul_le_mul_right n hq)⟩
  have hl : Tendsto (fun n : ℕ => (q : ℝ)^(r-1)*(1-edgeDensity (q*n) (q*(k-1)+1) r))
      atTop (𝓝 ((q : ℝ)^(r-1)*(1-e))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (he.comp cofinal))
  apply le_of_tendsto_of_tendsto hl (tendsto_const_nhds.sub hd)
  exact eventually_atTop.mpr ⟨r,fun _ hn => finite_ratio hq hr hrk hn⟩

theorem monotone_count {n r k l : ℕ} (hrk : r ≤ k) (hkl : k ≤ l) :
    Hypergraph.cliqueExtremalNumber n r k ≤ Hypergraph.cliqueExtremalNumber n r l := by
  obtain ⟨H,hu,hf,hsize⟩ := exists_cliqueExtremalNumber_family n hrk
  have freeL : ¬ H.ContainsCompleteHypergraph r l := by
    rintro ⟨S,hs,full⟩
    obtain ⟨T,ht,sz⟩ := exists_subset_card_eq (hkl.trans_eq hs.symm)
    exact hf ⟨T,sz,(powersetCard_mono ht).trans full⟩
  rw [← hsize]
  exact Blowup.card_le_extremal_of_equiv (Equiv.refl _) H hu freeL

theorem monotone_limit {r k l : ℕ} {d e : ℝ} (hrk : r ≤ k) (hkl : k ≤ l)
    (hd : HasDensity k r d) (he : HasDensity l r e) : d ≤ e := by
  apply le_of_tendsto_of_tendsto hd he
  apply Filter.Eventually.of_forall
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast monotone_count (n := n) hrk hkl

end FleetHelpers.BalancedJoin
