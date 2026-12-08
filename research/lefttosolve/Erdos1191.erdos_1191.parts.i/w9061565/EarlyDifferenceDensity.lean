import SparseDifferenceCase

/-!
# Early Sidon Difference Density
-/

namespace EarlyDifferenceDensity

open ConcreteSidonBlocks RankPrefixStabilization RankDensityTransfer
open Finset Set Filter

/-- Positive gaps below W having a representing pair whose upper endpoint is
strictly smaller than the square of the gap. -/
noncomputable def earlyGaps (S : Set ℕ) (W : ℕ) : Finset ℕ := by
  classical exact (Finset.range W).filter fun d => 0<d ∧ ∃ a ∈ S, a+d ∈ S ∧ a+d < d^2

noncomputable def earlyCount (S : Set ℕ) (W : ℕ) := (earlyGaps S W).card

private theorem mem_early {S : Set ℕ} {W d : ℕ} :
    d ∈ earlyGaps S W ↔ d < W ∧ 0<d ∧ ∃ a ∈ S, a+d ∈ S ∧ a+d<d^2 := by
  classical simp [earlyGaps]

theorem earlyCount_mono (S : Set ℕ) : Monotone (earlyCount S) := by
  intro W V h
  apply Finset.card_le_card
  intro d hd
  exact mem_early.mpr ⟨(mem_early.mp hd).1.trans_le h,(mem_early.mp hd).2⟩

private theorem initial_count {S : Set ℕ} {t T : ℕ} (ht : t ≤ T) :
    prefixCard (initialMarks S T : Set ℕ) t = prefixCard S t := by
  have eq : initialMarks (initialMarks S T : Set ℕ) t = initialMarks S t := by
    ext a
    simp only [mem_prefix, Finset.mem_coe]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,h.1.trans_le ht,h.2⟩
  exact congrArg Finset.card eq

/-- Restricting both endpoints below P² leaves at most P possible gaps that
fail the early representation test. -/
theorem truncated_differences (S : Set ℕ) (P T W : ℕ) (ht : T ≤ P^2) :
    diffCard (initialMarks S T : Set ℕ) W ≤ (P+1) + earlyCount S W := by
  classical
  have hsub : diffs (initialMarks S T : Set ℕ) W ⊆ Finset.range (P+1) ∪ earlyGaps S W := by
    intro d hd
    obtain ⟨hw, hp, a, ha, hb⟩ := mem_diffs.mp hd
    by_cases hs : d ≤ P
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · have hd2 : P^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) 2
      exact Finset.mem_union_right _ (mem_early.mpr
        ⟨hw,hp,a,(mem_prefix.mp ha).2,(mem_prefix.mp hb).2,(mem_prefix.mp hb).1.trans_le (ht.trans hd2)⟩)
  simpa [diffCard,earlyCount] using
    (Finset.card_le_card hsub).trans (Finset.card_union_le (Finset.range (P+1)) (earlyGaps S W))

theorem interpolate {f g : ℕ → ℕ} {q c K : ℕ} (hf : StrictMono f) (hg : Monotone g)
    (step : ∀ k, f (k+1) ≤ q*f k) (along : ∀ k ≥ K, f k ≤ c*g (f k)) :
    ∀ W ≥ f K, W ≤ (q*c)*g W := by
  intro W hW
  have hex : ∃ j, W < f j := ⟨W+1,(Nat.lt_succ_self W).trans_le (hf.id_le _)⟩
  let j := Nat.find hex
  have hj : W < f j := Nat.find_spec hex
  have hK : K < j := by
    by_contra! hh
    exact (not_lt_of_ge (hf.monotone hh)) (hW.trans_lt hj)
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hk : f k ≤ W := by
    by_contra! h
    have hm : j ≤ k := Nat.find_min' hex h
    omega
  rw [he] at hj
  calc
    W ≤ f (k+1) := hj.le
    _ ≤ q * f k := step k
    _ ≤ q * (c*g (f k)) := Nat.mul_le_mul_left _ (along k (by omega))
    _ ≤ (q*c)*g W := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hg hk)

private theorem large_prefix (S : Set ℕ) (sid : IsSidon S) (D k : ℕ) (hk : 6*(D+1) ≤ k) :
    let p := 4^(2*k)
    let t := width D k * 4^k
    t ≤ p^2 ∧ prefixCard S t ≤ 2*p := by
  dsimp only
  have g : (k+1)^2 ≤ (4:ℕ)^k := by
    have h := Nat.pow_le_pow_left (show k+1 ≤ 2^k from Nat.lt_two_pow_self) 2
    rwa [← pow_mul, Nat.mul_comm k 2, pow_mul] at h
  have hcoef : 2*(D+1)*(3*k+1) ≤ 4^k := by
    apply le_trans _ g
    nlinarith [Nat.mul_le_mul_right (k+1) hk]
  have ht : 2*(width D k*4^k) ≤ (4^(2*k))^2 := by
    unfold width
    calc
      _ = (2*(D+1)*(3*k+1))*(4^(2*k)*4^k) := by ring
      _ ≤ 4^k*(4^(2*k)*4^k) := Nat.mul_le_mul_right _ hcoef
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
  refine ⟨by omega,?_⟩
  have hu := prefix_card_sub_one S sid (width D k*4^k)
  have hp : 0 < (4:ℕ)^(2*k) := by positivity
  by_contra! hh
  let b := prefixCard S (width D k * 4^k)
  have h₁ : 4^(2*k) < b := by dsimp [b]; omega
  have h₂ : 4^(2*k) ≤ b-1 := by omega
  have hlt : (4^(2*k))^2 < b*(b-1) := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_of_pos_right h₁ hp).trans_le (Nat.mul_le_mul_left _ h₂)
  change b*(b-1) ≤ _ at hu
  omega

/-- For every infinite capped Sidon set, a positive proportion of gaps is
represented below its own square. The global difference set may be complete. -/
theorem early_at_all_large_widths {D : ℕ} {a : ℕ → ℕ} (h : InfiniteRuler D a) :
    ∃ N, ∀ W ≥ N, W ≤ 3072*(D+1)*earlyCount (Set.range a) W := by
  let S := Set.range a
  have sid : IsSidon S := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ he
    rcases h.uniqueSums i u j v he with q|q
    · exact Or.inl ⟨congrArg a q.1,congrArg a q.2⟩
    · exact Or.inr ⟨congrArg a q.1,congrArg a q.2⟩
  have ctr {n t : ℕ} (ht : a n < t) : n ≤ prefixCard S t := by
    have hm : ∀ i ∈ Finset.range n, a i ∈ initialMarks S t := by
      exact fun i hi => mem_prefix.mpr ⟨(h.increasing (Finset.mem_range.mp hi)).trans ht,⟨i,rfl⟩⟩
    simpa [prefixCard] using Finset.card_le_card_of_injOn a hm h.increasing.injective.injOn
  let K := max 47 (6*(D+1))
  have along : ∀ k ≥ K, width D k ≤ (48*(D+1))*earlyCount S (width D k) := by
    intro k hk
    let W := width D k
    let T := W*4^k
    let P := 4^(2*k)
    let F : Set ℕ := initialMarks S T
    have sidF : IsSidon F := fun _ ha _ hb _ hc _ hd he =>
      sid _ (mem_prefix.mp ha).2 _ (mem_prefix.mp hb).2 _ (mem_prefix.mp hc).2 _ (mem_prefix.mp hd).2 he
    have hcap (r : ℕ) (hr : r ≤ k) : (2:ℝ)^(2*k)*(2:ℝ)^r ≤ (prefixCard F (W*4^r):ℝ) := by
      have hn := (h.bounded (2*k+r)).trans_lt (width_rank hr)
      have hu : W*4^r ≤ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr)
      rw [← pow_add, show prefixCard F (W*4^r) = _ from initial_count hu]
      exact_mod_cast ctr hn
    have hb := concrete_budget F sidF W k (width_pos D k) ((2:ℝ)^(2*k)) (by positivity) hcap
    have poweq : ((2:ℝ)^(2*k))^2 = (4:ℝ)^(2*k) := by
      rw [← pow_mul,Nat.mul_comm (2*k) 2,pow_mul]; norm_num
    rw [poweq, show prefixCard F (W*4^k) = _ from initial_count (le_refl T)] at hb
    have hnat : (k+1)*P ≤ 4*prefixCard S T + 8*diffCard F W := by exact_mod_cast hb
    have bound := large_prefix S sid D k ((Nat.le_max_right _ _).trans hk)
    have he : diffCard F W ≤ (P+1) + earlyCount S W := truncated_differences S P T W bound.1
    have hB : prefixCard S T ≤ 2*P := bound.2
    have hp : 0 < P := by dsimp [P]; positivity
    have h47 : 47 ≤ k := (Nat.le_max_left _ _).trans hk
    have hm : (k+1)*P ≤ 16*earlyCount S W := by
      nlinarith only [hnat,he,hB,show 1 ≤ P from hp,
        Nat.mul_le_mul_right P (show 48 ≤ k+1 by omega)]
    change (D+1)*(3*k+1)*P ≤ (48*(D+1))*earlyCount S W
    nlinarith only [Nat.mul_le_mul_left (3*(D+1)) hm, Nat.zero_le ((D+1)*P)]
  have inc : StrictMono (width D) := by
    apply strictMono_nat_of_lt_succ
    intro k
    unfold width
    rw [show 2*(k+1)=2*k+2 by omega,pow_add]
    have hp : 0 < (D+1)*4^(2*k) := by positivity
    norm_num
    nlinarith [Nat.zero_le (D*k*4^(2*k)),Nat.zero_le (k*4^(2*k))]
  have step (k : ℕ) : width D (k+1) ≤ 64*width D k := by
    unfold width
    rw [show 2*(k+1)=2*k+2 by omega,pow_add]
    have hcoef : 3*(k+1)+1 ≤ 4*(3*k+1) := by omega
    have hh := Nat.mul_le_mul_right (4^(2*k)) (Nat.mul_le_mul_left (D+1) hcoef)
    norm_num
    nlinarith only [hh]
  refine ⟨width D K,?_⟩
  simpa only [show 64*(48*(D+1))=3072*(D+1) by ring] using
    (interpolate inc (earlyCount_mono S) step along)

end EarlyDifferenceDensity
