import PowerEndpointScales

/-!
# Power Endpoint Sidon Density
-/

namespace PowerEndpointDensity

open ConcreteSidonBlocks RankPrefixStabilization RankDensityTransfer
open Finset Set Filter

/-- For positive m, the larger endpoint lies below the individual gap to
the power 1+1/m. Integer powers retain the strict cutoff exactly. -/
noncomputable def powerGaps (S : Set ℕ) (m W : ℕ) : Finset ℕ := by
  classical exact (Finset.range W).filter fun d =>
    0 < d ∧ ∃ a ∈ S, a+d ∈ S ∧ (a+d)^m < d^(m+1)

noncomputable def powerCount (S : Set ℕ) (m W : ℕ) := (powerGaps S m W).card

private theorem mem_power {S : Set ℕ} {m W d : ℕ} :
    d ∈ powerGaps S m W ↔ d < W ∧ 0 < d ∧ ∃ a ∈ S, a+d ∈ S ∧ (a+d)^m < d^(m+1) := by
  classical simp [powerGaps]

theorem powerCount_mono (S : Set ℕ) (m : ℕ) : Monotone (powerCount S m) := by
  intro W V h
  apply Finset.card_le_card
  intro d hd
  exact mem_power.mpr ⟨(mem_power.mp hd).1.trans_le h,(mem_power.mp hd).2⟩
private theorem initial_count {S : Set ℕ} {t T : ℕ} (ht : t ≤ T) :
    prefixCard (initialMarks S T : Set ℕ) t = prefixCard S t := by
  have eq : initialMarks (initialMarks S T : Set ℕ) t = initialMarks S t := by
    ext a
    simp only [mem_prefix, Finset.mem_coe]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,h.1.trans_le ht,h.2⟩
  exact congrArg Finset.card eq


theorem truncate (S : Set ℕ) (m P T W : ℕ) (hm : 0 < m) (ht : T^m ≤ P^(m+1)) :
    diffCard (initialMarks S T : Set ℕ) W ≤ (P+1) + powerCount S m W := by
  classical
  have hsub : diffs (initialMarks S T : Set ℕ) W ⊆ Finset.range (P+1) ∪ powerGaps S m W := by
    intro d hd
    obtain ⟨hw,hp,a,ha,hb⟩ := mem_diffs.mp hd
    by_cases hs : d ≤ P
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · have hd2 : P^(m+1) ≤ d^(m+1) := Nat.pow_le_pow_left (by omega) _
      have hbpow : (a+d)^m < T^m := Nat.pow_lt_pow_left (mem_prefix.mp hb).1 (by omega)
      exact Finset.mem_union_right _ (mem_power.mpr
        ⟨hw,hp,a,(mem_prefix.mp ha).2,(mem_prefix.mp hb).2,hbpow.trans_le (ht.trans hd2)⟩)
  simpa [diffCard,powerCount] using
    (Finset.card_le_card hsub).trans (Finset.card_union_le (Finset.range (P+1)) (powerGaps S m W))

/-- Every capped infinite ruler represents a positive proportion of gaps
by endpoints satisfying the chosen power cutoff, at every large width. -/
theorem power_at_all_large_widths {D : ℕ} {a : ℕ → ℕ} (h : InfiniteRuler D a)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∃ N, ∀ W ≥ N, W ≤ C*powerCount (Set.range a) m W := by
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
  let K := max 47 (12*(D+1)*(m+1))
  let C := 16*(D+1)*(3*m+1)
  have along : ∀ k ≥ K, width D (m*k) ≤ C*powerCount S m (width D (m*k)) := by
    intro k hk
    let W := width D (m*k)
    let T := W*4^k
    let P := 4^(2*(m*k))
    let F : Set ℕ := initialMarks S T
    have sidF : IsSidon F := fun _ ha _ hb _ hc _ hd he =>
      sid _ (mem_prefix.mp ha).2 _ (mem_prefix.mp hb).2 _ (mem_prefix.mp hc).2 _ (mem_prefix.mp hd).2 he
    have hkm : k ≤ m*k := by simpa using Nat.mul_le_mul_right k hm
    have hcap (r : ℕ) (hr : r ≤ k) : (2:ℝ)^(2*(m*k))*(2:ℝ)^r ≤ (prefixCard F (W*4^r):ℝ) := by
      have hn := (h.bounded (2*(m*k)+r)).trans_lt (width_rank (hr.trans hkm))
      have hu : W*4^r ≤ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr)
      rw [← pow_add, show prefixCard F (W*4^r) = _ from initial_count hu]
      exact_mod_cast ctr hn
    have hb := concrete_budget F sidF W k (width_pos D (m*k)) ((2:ℝ)^(2*(m*k))) (by positivity) hcap
    have poweq : ((2:ℝ)^(2*(m*k)))^2 = (4:ℝ)^(2*(m*k)) := by
      rw [← pow_mul,Nat.mul_comm (2*(m*k)) 2,pow_mul]; norm_num
    rw [poweq, show prefixCard F (W*4^k) = _ from initial_count (le_refl T)] at hb
    have hnat : (k+1)*P ≤ 4*prefixCard S T + 8*diffCard F W := by exact_mod_cast hb
    obtain ⟨ht,hpow⟩ := PowerEndpointScales.scale_bounds D m k hm ((Nat.le_max_right _ _).trans hk)
    have he : diffCard F W ≤ (P+1) + powerCount S m W := truncate S m P T W (by omega) hpow
    have hp : 0 < P := by dsimp [P]; positivity
    have hB : prefixCard S T ≤ 2*P := by
      have hu := prefix_card_sub_one S sid T
      by_contra! hh
      let b := prefixCard S T
      have h₁ : P < b := by dsimp [b]; omega
      have h₂ : P ≤ b-1 := by omega
      have hlt : P^2 < b*(b-1) := by
        rw [pow_two]
        exact (Nat.mul_lt_mul_of_pos_right h₁ hp).trans_le (Nat.mul_le_mul_left _ h₂)
      change 2*T ≤ P^2 at ht
      change b*(b-1) ≤ _ at hu
      omega
    have h47 : 47 ≤ k := (Nat.le_max_left _ _).trans hk
    have hsmall : (k+1)*P ≤ 16*powerCount S m W := by
      nlinarith only [hnat,he,hB,show 1 ≤ P from hp,
        Nat.mul_le_mul_right P (show 48 ≤ k+1 by omega)]
    have hc : 3*(m*k)+1 ≤ (3*m+1)*(k+1) := by nlinarith
    calc
      width D (m*k) = (D+1)*(3*(m*k)+1)*P := rfl
      _ ≤ (D+1)*((3*m+1)*(k+1))*P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left _ hc)
      _ = ((D+1)*(3*m+1))*((k+1)*P) := by ring
      _ ≤ ((D+1)*(3*m+1))*(16*powerCount S m W) := Nat.mul_le_mul_left _ hsmall
      _ = C*powerCount S m W := by dsimp [C]; ring
  let q := (3*m+1)*4^(2*m)
  refine ⟨q*C,by dsimp [q,C]; positivity,width D (m*K),?_⟩
  exact EarlyDifferenceDensity.interpolate (f := fun k => width D (m*k)) (g := powerCount S m)
    (K := K) (PowerEndpointScales.width_strict D m hm)
    (powerCount_mono S m) (PowerEndpointScales.width_ratio D m) along

end PowerEndpointDensity
