import FractionalCoinTransfer
import NoTwoCoinRay
import OneSidedWitness

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinPredecessor489584
open IndependentCoins489584.Corridor IndependentCoins489584.OneSided

/-- The exact local ray exclusion needed for the first-offset comparison.
    The full corridor proof must establish this predicate from the original
    hypotheses; no theorem in this file asserts it without that proof. -/
def GuardedCorridors (R : ℕ → Multiset ℕ) (k A : ℕ) : Prop :=
  ∀ q e N : ℕ, 1 ≤ q → e+requiredDepth q ≤ k →
    2^k ≤ N → N+2^k < 2*A →
    ¬ ∀ t : ℕ, (R (N+t*2^e)).card ≤ q

theorem scaled_digitMask_sum (xs : List ℕ) (r : ℕ) :
    (digitMask (xs.map (fun e => r+e))).sum =
      2^r * (xs.map (fun e => (2:ℕ)^e)).sum := by
  induction xs with
  | nil => simp [digitMask]
  | cons e es ih => simp [digitMask,ih,pow_add,mul_add]

theorem scaled_descending (xs : List ℕ) (r : ℕ) (hsort : xs.Pairwise (· > ·)) :
    (xs.map (fun e => r+e)).Pairwise (· > ·) := by
  exact List.pairwise_map.mpr (hsort.imp (fun h => Nat.add_lt_add_left h r))

theorem scaled_prefix_count (xs pre post : List ℕ) (r e : ℕ)
    (hsort : xs.Pairwise (· > ·)) (hsplit : xs.map (fun j => r+j)=pre++e::post) :
    ∃ j ∈ xs, e=r+j ∧
      (xs.filter (fun f => decide (j≤f))).length=pre.length+1 := by
  have hem : e ∈ xs.map (fun j => r+j) := by simp [hsplit]
  obtain ⟨j, hj, hje⟩ := List.mem_map.mp hem
  have hs := scaled_descending xs r hsort
  have hb := descending_split_bounds hs hsplit
  have hpre : pre.filter (fun f => decide (e≤f))=pre := by
    apply List.filter_eq_self.mpr
    intro f hf
    simp [(hb.1 f hf).le]
  have hpost : post.filter (fun f => decide (e≤f))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    have ht := hb.2 f hf
    simp [show ¬e≤f by omega]
  have hfiltered : ((xs.map (fun j => r+j)).filter (fun f => decide (e≤f))).length=
      pre.length+1 := by
    rw [hsplit]
    simp [List.filter_append,hpre,hpost]
  refine ⟨j, hj, hje.symm, ?_⟩
  simpa [List.filter_map,Function.comp_def,←hje] using hfiltered

theorem no_low_three {S : Set ℕ} (hp : ∀ a ∈ S, 0 < a)
    (gap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n)) :
    IndependentCoins489584.NoLowDyadicRay R 3 := by
  intro x e q hq
  by_contra! bad
  apply IndependentCoins489584.RankTwo.no_two_coin_ray hp gap hu (x+2^e) (2^e) (by positivity)
  intro t
  exact ⟨R (x+2^e+t*2^e), (hR _).1, (bad t).trans (by omega)⟩

theorem singleton_shortest {S : Set ℕ} {a : ℕ} (ha : a ∈ S) (hpos : 0<a) :
    IsShortest S a ({a} : Multiset ℕ) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro x hx
      have he : x=a := by simpa using hx
      simpa only [he] using ha
    · simp
  · intro T hT
    simp only [Multiset.card_singleton]
    by_contra! hsmall
    have hz : T=0 := Multiset.card_eq_zero.mp (by omega)
    have ht := hT.2
    simp only [hz, Multiset.sum_zero] at ht
    omega

theorem pair_shortest_of_absent_total {S : Set ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hpos : 0<a+b) (habs : a+b ∉ S) :
    IsShortest S (a+b) (a ::ₘ b ::ₘ 0) := by
  have hrep : IsRep S (a+b) (a ::ₘ b ::ₘ 0) := by
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · simp
  refine ⟨hrep, fun T hT => ?_⟩
  simp only [Multiset.card_cons, Multiset.card_zero]
  by_contra! hsmall
  rcases Nat.eq_zero_or_pos T.card with hzero | hnonzero
  · have hz : T=0 := Multiset.card_eq_zero.mp hzero
    have ht := hT.2
    simp only [hz, Multiset.sum_zero] at ht
    omega
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
    have hc := hT.1 c (by simp)
    have hs : c=a+b := by simpa using hT.2
    exact habs (hs ▸ hc)

/-- A descending mask whose every predecessor meets the local corridor
    guard is shortest, provided its complete payment retains one block
    of room. This uses the full first-failure/rank-step argument. -/
theorem guarded_mask_shortest {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k A : ℕ) (hcorridor : GuardedCorridors R k A)
    (hpows : ∀ e ≤ k, 2^e ∈ S) (U : Multiset ℕ) (es : List ℕ)
    (hU : IsShortest S U.sum U) (hUcard : 1 ≤ U.card) (hUsum : 2^k ≤ U.sum)
    (hsort : es.Pairwise (· > ·)) (habs : ∀ e ∈ es, 2^e ∉ U)
    (hroom : (U+digitMask es).sum+2^k < 2*A)
    (hguard : ∀ pre e post, es=pre++e::post →
      e+requiredDepth (U.card+pre.length) ≤ k) :
    IsShortest S (U+digitMask es).sum (U+digitMask es) := by
  by_contra hfail
  obtain ⟨pre, e, post, hsplit, hgood, hbad⟩ := first_nonshortest_prefix es U hU hfail
  let V := U+digitMask pre
  let q := V.card
  have hqcard : q=U.card+pre.length := by simp [q,V]
  have hqpos : 1≤q := by omega
  have hg : e+requiredDepth q≤k := by simpa only [hqcard] using hguard pre e post hsplit
  have hqdepth := rank_le_requiredDepth q
  have heq : e+q≤k := by omega
  have hem : e ∈ es := by simp [hsplit]
  have hpre := (descending_split_bounds hsort hsplit).1
  have habsV : 2^e ∉ V := by
    intro hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · exact habs e hem hm
    · obtain ⟨f, hf, hef⟩ := mem_digitMask.mp hm
      have heq' : e=f := Nat.pow_right_injective (by decide) hef
      have ht := hpre f hf
      omega
  have hV : R V.sum=V := shortest_unique hu (hR _) hgood
  have hVs : 2^k≤V.sum := by
    rw [Multiset.sum_add]
    exact hUsum.trans (Nat.le_add_right _ _)
  have hrep : IsRep S (2^e ::ₘ V).sum (2^e ::ₘ V) := by
    constructor
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hpows e (by omega)
      · exact hgood.1.1 x hx
    · rfl
  have hdrop : (R (V.sum+2^e)).card≤q := by
    have ht := nonshortest_card_lt R hR hrep hbad
    simp only [Multiset.sum_cons,Multiset.card_cons] at ht
    simpa only [Nat.add_comm V.sum (2^e)] using Nat.lt_succ_iff.mp ht
  have hchain (i : ℕ) (hi : i≤q) : 2^i*2^e∈S := by
    rw [← pow_add]
    exact hpows (i+e) (by omega)
  have hpower : 2^q*2^e≤V.sum := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hVs
  have hray : ∀ t : ℕ, (R (V.sum+2^e+t*2^e)).card≤q :=
    rank_step_ray hu R hR V.sum (2^e) q (by positivity) hqpos (by rw [hV])
      hchain hpower (by simpa only [hV] using habsV) hdrop
  have hfull : (U+digitMask es).sum = V.sum+2^e+(digitMask post).sum := by
    rw [hsplit, digitMask_append]
    simp only [digitMask, Multiset.sum_add, Multiset.sum_cons]
    simp only [V,Multiset.sum_add]
    omega
  exact hcorridor q e (V.sum+2^e) hqpos hg
    (hVs.trans (Nat.le_add_right _ _)) (by omega) hray

theorem contradiction_of_guarded_comparison {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k A : ℕ) (hcorridor : GuardedCorridors R k A)
    (hpows : ∀ e ≤ k, 2^e ∈ S) (U : Multiset ℕ) (es : List ℕ)
    (hU : IsShortest S U.sum U) (hUcard : 1≤U.card) (hUsum : 2^k≤U.sum)
    (hsort : es.Pairwise (· > ·)) (habs : ∀ e ∈ es, 2^e ∉ U)
    (hroom : (U+digitMask es).sum+2^k < 2*A)
    (hguard : ∀ pre e post, es=pre++e::post →
      e+requiredDepth (U.card+pre.length) ≤ k)
    (T : Multiset ℕ) (hT : IsRep S (U+digitMask es).sum T)
    (hTcard : T.card≤(U+digitMask es).card) (hne : T≠U+digitMask es) : False := by
  have hs := guarded_mask_shortest hu R hR k A hcorridor hpows U es
    hU hUcard hUsum hsort habs hroom hguard
  have hshort : IsShortest S (U+digitMask es).sum T :=
    ⟨hT, fun W hW => hTcard.trans (hs.2 W hW)⟩
  exact hne (shortest_unique hu hshort hs)

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.no_low_three
#print axioms IndependentCoins489584.RootAssembly.guarded_mask_shortest
#print axioms IndependentCoins489584.RootAssembly.contradiction_of_guarded_comparison
