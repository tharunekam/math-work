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

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584
open IndependentCoins489584.Corridor IndependentCoins489584.OneSided

/-- The positive side's true shortest anchor, with precisely the cost used
    by the signed-word certificate. Its ordinary digits lie below 2^d. -/
theorem positive_signed_anchor {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k d : ℕ) (hd : d≤k) (merged terminal : Bool)
    (hpows : ∀ e≤k, 2^e∈S) (hray : IndependentCoins489584.NoLowDyadicRay R 3)
    (hm : merged=true → d=k ∧ 2^(k+1)∈S)
    (hu' : merged=false → d=k → 2^(k+1)∉S) :
    ∃ U : Multiset ℕ, IsShortest S U.sum U ∧
      U.card=1+topPrice merged terminal ∧
      U.sum=2^k+bitNat terminal*2^d ∧
      (∀ a∈U, 2^d≤a) ∧ (∀ a∈U, a≤2^k ∨ a=2^(k+1)) := by
  let U : Multiset ℕ :=
    if terminal then (if merged then {2^(k+1)} else 2^d ::ₘ {2^k}) else {2^k}
  have hB : 2^k∈S := hpows k le_rfl
  have hD : 2^d∈S := hpows d hd
  have hBshort := singleton_shortest hB (by positivity)
  have hRB : R (2^k)={2^k} := shortest_unique hu (hR _) hBshort
  have hshort : IsShortest S U.sum U := by
    cases terminal with
    | false => simpa [U] using hBshort
    | true =>
      cases merged with
      | true =>
        have hM := singleton_shortest (hm rfl).2 (by positivity)
        simpa [U] using hM
      | false =>
        by_cases heq : d=k
        · have hnot : 2^d+2^k∉S := by
            simpa [heq,pow_succ',two_mul] using hu' rfl heq
          have hM := pair_shortest_of_absent_total hD hB (by positivity) hnot
          simpa [U] using hM
        · have hlt : d<k := by omega
          have hpow : (2:ℕ)^d<2^k := Nat.pow_lt_pow_right (by decide) hlt
          have hnext := IndependentCoins489584.augment_digit hu R hR hray hpows
            (x := 2^k) (q := 1) (e := d) (by rfl) (by decide)
            (by simp [hRB]) (by decide) (by omega) (by simp [hRB,ne_of_lt hpow])
          have hM := hR (2^k+2^d)
          rw [hnext,hRB] at hM
          simpa [U,Nat.add_comm] using hM
  have hDB : (2:ℕ)^d≤2^k := Nat.pow_le_pow_right (by decide) hd
  have hDnext : (2:ℕ)^d≤2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨U,hshort,?_,?_,?_,?_⟩
  · cases terminal <;> cases merged <;> simp [U,topPrice]
  · cases terminal with
    | false => simp [U,bitNat]
    | true =>
      cases merged with
      | false => simp [U,bitNat,Nat.add_comm]
      | true => simp [U,bitNat,(hm rfl).1,pow_succ',two_mul]
  · cases terminal <;> cases merged <;> simp [U,hDB,hDnext]
  · cases terminal <;> cases merged <;> simp [U,hDB]

/-- The signed witness's word width has the correct physical binary scale.
    The comparison with half a binary block determines the terminal policy
    before choosing the witness. -/
theorem signed_width_scale (k r u w : ℕ) (hu : 0<u)
    (hsmall : u*2^r<2^k) (hlead : 2^w≤2*u) (hupper : u<2^w) :
    w+r≤k ∧ (2^k≤2*(u*2^r) → w+r=k) := by
  have hQ : 0<(2:ℕ)^r := by positivity
  have hUp : u*2^r<2^(w+r) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hupper hQ
  have hDown : (2:ℕ)^(w+r)≤2*(u*2^r) := by
    rw [pow_add]
    calc
      2^w*2^r≤(2*u)*2^r := Nat.mul_le_mul_right _ hlead
      _=2*(u*2^r) := by ring
  have hk : w+r≤k := by
    by_contra! hlarge
    have ht : (2:ℕ)^(k+1)≤2^(w+r) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at ht
    omega
  refine ⟨hk,?_⟩
  intro hlarge
  by_contra hne
  have hle : w+r+1≤k := by omega
  have ht : (2:ℕ)^(w+r+1)≤2^k := Nat.pow_le_pow_right (by decide) hle
  rw [pow_succ'] at ht
  omega

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.positive_signed_anchor
#print axioms IndependentCoins489584.RootAssembly.signed_width_scale
