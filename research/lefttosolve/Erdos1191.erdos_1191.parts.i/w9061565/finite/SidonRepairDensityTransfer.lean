import SidonRepairDensity
import ConcreteSidonBlocks

namespace SidonRepairDensityTransfer

open ConcreteSidonBlocks (initialMarks prefixCard diffs diffCard)
open SidonRepairDensity (Repairable oldOrHard finite_density_budget)
open Filter

noncomputable def hardMarks (S : Set ℕ) (K N : ℕ) : Finset ℕ := by
  classical exact (Finset.range N).filter (fun x => x ∉ S ∧ ¬ Repairable S K x)

private theorem prefix_small (S : Set ℕ) (sid : IsSidon S) (r N : ℕ) (hr : 0 < r)
    (large : 4*r*r ≤ N) : r*prefixCard S N ≤ N := by
  let p := prefixCard S N
  have budget : p*(p-1) ≤ 2*N := ConcreteSidonBlocks.prefix_card_sub_one S sid N
  by_contra! fail
  change N < r*p at fail
  have big : 2*r+1 < p := by
    by_contra! h
    have hm := Nat.mul_le_mul_left r h
    have hrr : r ≤ r*r := by simpa using Nat.mul_le_mul_left r (show 1 ≤ r by omega)
    nlinarith
  have gap : 2*r ≤ p-1 := by omega
  have hmul := Nat.mul_le_mul_left p gap
  nlinarith

private theorem diff_shift (S : Set ℕ) (N L : ℕ) :
    diffCard S N ≤ diffCard S (N-L) + L := by
  have sub : diffs S N ⊆ diffs S (N-L) ∪ Finset.Ico (N-L) N := by
    intro d hd
    obtain ⟨hn,hp,wr⟩ := ConcreteSidonBlocks.mem_diffs.mp hd
    by_cases h : d < N-L
    · exact Finset.mem_union_left _ (ConcreteSidonBlocks.mem_diffs.mpr ⟨h,hp,wr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hn⟩)
  have hu := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  simp only [Nat.card_Ico] at hu
  change (diffs S N).card ≤ (diffs S (N-L)).card + L
  omega

private theorem old_hard_count (S : Set ℕ) (K N : ℕ) :
    (oldOrHard S K (Finset.range N)).card ≤ (hardMarks S K N).card + prefixCard S N := by
  classical
  have sub : oldOrHard S K (Finset.range N) ⊆ hardMarks S K N ∪ initialMarks S N := by
    intro x hx
    obtain ⟨hn,h⟩ := Finset.mem_filter.mp hx
    by_cases hs : x ∈ S
    · exact Finset.mem_union_right _ (ConcreteSidonBlocks.mem_prefix.mpr ⟨Finset.mem_range.mp hn,hs⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hs,h.resolve_left hs⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/-- For each fixed precision r, the difference density is eventually at most
the density of genuinely missing hard insertions plus 3/r. -/
theorem eventually_scaled_budget {S : Set ℕ} (inf : S.Infinite) (sid : IsSidon S)
    (K r : ℕ) (hr : 0 < r) : ∃ N₀, ∀ N ≥ N₀,
    r*diffCard S N ≤ r*(hardMarks S K N).card + 3*N := by
  classical
  let M := 4*K*r+1
  obtain ⟨B,hB,hM⟩ := inf.exists_subset_card_eq M
  let L := B.sup id
  refine ⟨max (4*r*r) (r*L), ?_⟩
  intro N hN
  have big := (Nat.le_max_left (4*r*r) (r*L)).trans hN
  have shift := (Nat.le_max_right (4*r*r) (r*L)).trans hN
  have pre := prefix_small S sid r N hr big
  have cheap := finite_density_budget sid K B (diffs S (N-L)) (Finset.range N)
    (fun _ hb => hB hb) (fun d hd => by
      obtain ⟨_, _, u, hu, huv⟩ := ConcreteSidonBlocks.mem_diffs.mp hd
      exact ⟨u,hu,u+d,huv,rfl⟩) (fun b hb d hd => by
        have hbL : b ≤ L := Finset.le_sup (f := id) hb
        have hdN := (ConcreteSidonBlocks.mem_diffs.mp hd).1
        exact Finset.mem_range.mpr (by omega))
  rw [hM, Finset.card_range] at cheap
  change M*diffCard S (N-L) ≤ 4*K*N + M*(oldOrHard S K (Finset.range N)).card at cheap
  have d := Nat.mul_le_mul_left M (diff_shift S N L)
  have h := Nat.mul_le_mul_left M (old_hard_count S K N)
  have budget : M*diffCard S N ≤ 4*K*N + M*((hardMarks S K N).card+prefixCard S N)+M*L := by
    nlinarith
  have kM : 4*K*r ≤ M := by dsimp [M]; omega
  have hk := Nat.mul_le_mul_right N kM
  have hp := Nat.mul_le_mul_left M pre
  have hl := Nat.mul_le_mul_left M shift
  have hb := Nat.mul_le_mul_left r budget
  have final : M*(r*diffCard S N) ≤ M*(r*(hardMarks S K N).card+3*N) := by
    nlinarith only [hk,hp,hl,hb]
  exact Nat.le_of_mul_le_mul_left final (show 0 < M by dsimp [M]; omega)

/-- The normalized hard-insertion count eventually dominates the normalized
difference count to any prescribed positive error. -/
theorem normalized_transfer {S : Set ℕ} (inf : S.Infinite) (sid : IsSidon S)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    (diffCard S N : ℝ)/N ≤ ((hardMarks S K N).card : ℝ)/N + ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (3/ε)
  have hscale := (div_lt_iff₀ hε).mp hr
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r from (div_pos (by norm_num) hε).trans hr)
  obtain ⟨N₀,hN₀⟩ := eventually_scaled_budget inf sid K r hr'
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hN hpos
  have hreal : (r:ℝ)*diffCard S N ≤ (r:ℝ)*(hardMarks S K N).card+3*N := by
    exact_mod_cast hN₀ N hN
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hstep : (diffCard S N : ℝ) ≤ (hardMarks S K N).card + ε*N := by
    apply le_of_mul_le_mul_left (a := (r:ℝ))
    · nlinarith only [hreal, mul_le_mul_of_nonneg_right hscale.le hn.le]
    · exact_mod_cast hr'
  apply (div_le_iff₀ hn).mpr
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  exact hstep

end SidonRepairDensityTransfer
