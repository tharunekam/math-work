import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import FleetHelpers.Density
import FleetHelpers.FiniteClique

/-!
The single-vertex deletion argument is adapted from the accepted Erdős 712
limit-existence proof in lefttosolve2/open-math-agents, commit
f97ead2fcafe1e6643ad7760676cbe567e7fb1a4, file
proofs/Erdos712.erdos_712.variants.limit_exists.lean (Apache-2.0).
We isolate its monotonicity inequality and combine it with a finite
missing-edge estimate to bound every possible value of the registered limit.
-/

open Filter Topology Finset

namespace FleetHelpers.Erdos712

open scoped Classical in
private lemma extremal_le_iff {n r b : ℕ} {P : Finset (Finset (Fin n)) → Prop} :
    Hypergraph.extremalNumber n r P ≤ b ↔
      ∀ H ⊆ (univ : Finset (Fin n)).powersetCard r, P H → H.card ≤ b :=
  ⟨fun h H h1 h2 => (le_sup (f := card) (by rw [mem_filter, mem_powerset]; exact ⟨h1, h2⟩)).trans h,
    fun h => Finset.sup_le fun H hH => by rw [mem_filter, mem_powerset] at hH; exact h H hH.1 hH.2⟩

/-- Deleting a uniformly sampled vertex cannot decrease the optimal normalized density. -/
theorem edgeDensity_succ_le {n r k : ℕ} (hn : r ≤ n) :
    edgeDensity (n+1) k r ≤ edgeDensity n k r := by
  classical
  let ex (j : ℕ) := Hypergraph.cliqueExtremalNumber j r k
  change (ex (n+1) : ℝ) / ((n+1).choose r : ℕ) ≤ (ex n : ℝ) / (n.choose r : ℕ)
  have hc : 0 < n + 1 - r := by omega
  have hk : ex (n + 1) * (n + 1 - r) ≤ (n + 1) * ex n := by
    rw [← Nat.le_div_iff_mul_le hc]
    refine extremal_le_iff.2 fun H h1 h2 => (Nat.le_div_iff_mul_le hc).2 ?_
    have hs : ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card = H.card * (n + 1 - r) := by
      simp_rw [card_filter]
      rw [sum_comm, card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun e he => ?_
      rw [← card_filter, show (univ.filter fun v : Fin (n + 1) => v ∉ e) = eᶜ by ext; simp,
        card_compl, Fintype.card_fin, (mem_powersetCard.1 (h1 he)).2, one_mul]
    rw [← hs]
    refine (sum_le_sum fun v _ => (?_ : (H.filter fun e => v ∉ e).card ≤ ex n)).trans_eq (by simp)
    let f := v.succAboveEmb
    let G := ((univ : Finset (Fin n)).powersetCard r).filter (·.map f ∈ H)
    have hsub : (H.filter fun e => v ∉ e) ⊆ G.image (·.map f) := fun e he => by
      rw [mem_filter] at he
      obtain ⟨u, -, rfl⟩ := subset_map_iff.1
        (show e ⊆ (univ : Finset (Fin n)).map f from fun x hx => by
          obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (fun h : x = v => he.2 (h ▸ hx))
          exact mem_map.2 ⟨z, mem_univ _, hz⟩)
      exact mem_image.2 ⟨u, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
        by simpa using (mem_powersetCard.1 (h1 he.1)).2⟩, he.1⟩, rfl⟩
    refine (card_le_card hsub).trans (card_image_le.trans (extremal_le_iff.1 le_rfl G (filter_subset _ _) ?_))
    rintro ⟨S, hS, hSG⟩
    refine h2 ⟨S.map f, by rw [card_map, hS], fun T hT => ?_⟩
    rw [mem_powersetCard] at hT
    obtain ⟨U, hU, rfl⟩ := subset_map_iff.1 hT.1
    rw [card_map] at hT
    exact (mem_filter.1 (hSG (mem_powersetCard.2 ⟨hU, hT.2⟩))).2
  have h1 : ex (n + 1) * n.choose r * (n + 1 - r) ≤ ex n * (n + 1).choose r * (n + 1 - r) := by
    nlinarith [Nat.mul_le_mul_right (n.choose r) hk, Nat.choose_mul_succ_eq n r]
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
    (by exact_mod_cast Nat.choose_pos hn)]
  exact_mod_cast Nat.le_of_mul_le_mul_right h1 hc

/-- Compare a limit with the density on any fixed ground set of at least r vertices. -/
theorem density_le_finite {k r m : ℕ} {d : ℝ} (hm : r ≤ m) (hd : HasDensity k r d) :
    d ≤ edgeDensity m k r := by
  have anti : Antitone (fun j : ℕ => edgeDensity (j + r) k r) :=
    antitone_nat_of_succ_le fun j => by
      simpa only [Nat.succ_add] using
        (edgeDensity_succ_le (n := j + r) (r := r) (k := k) (by omega))
  apply le_of_tendsto hd
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : m - r ≤ n - r := by omega
  simpa only [Nat.sub_add_cancel hm, Nat.sub_add_cancel (hm.trans hn)] using anti hmn

/-- For r ≤ k, each limit is at most 1 − 1 / choose(k,r). -/
theorem density_le_one_sub_inv_choose {k r : ℕ} {d : ℝ}
    (hrk : r ≤ k) (hd : HasDensity k r d) :
    d ≤ 1 - 1 / (k.choose r : ℝ) := by
  have hc : 0 < k.choose r := Nat.choose_pos hrk
  have hmiss := FleetHelpers.cliqueExtremalNumber_le_choose_sub_one
    (n := k) (r := r) (k := k) le_rfl
  have hn : Hypergraph.cliqueExtremalNumber k r k + 1 ≤ k.choose r := by omega
  have hr : (Hypergraph.cliqueExtremalNumber k r k : ℝ) + 1 ≤ (k.choose r : ℝ) := by
    exact_mod_cast hn
  have hc' : 0 < (k.choose r : ℝ) := by exact_mod_cast hc
  refine (density_le_finite hrk hd).trans ?_
  change (Hypergraph.cliqueExtremalNumber k r k : ℝ) / (k.choose r : ℝ) ≤ _
  rw [div_le_iff₀ hc', sub_mul, one_mul, div_mul_cancel₀ _ hc'.ne']
  linarith

theorem tetrahedron_density_le_three_quarters {d : ℝ} (hd : HasDensity 4 3 d) :
    d ≤ 3 / 4 := by
  calc
    d ≤ 1 - 1 / ((4 : ℕ).choose 3 : ℝ) :=
      density_le_one_sub_inv_choose (by decide : 3 ≤ 4) hd
    _ = 3 / 4 := by norm_num [Nat.choose]

end FleetHelpers.Erdos712
