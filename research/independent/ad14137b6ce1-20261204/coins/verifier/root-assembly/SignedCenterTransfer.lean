import GuardedCoinBridge
import SeparatedCoinMasks
import Mathlib.Data.Finset.Sort

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinPredecessor489584
open IndependentCoins489584.Corridor IndependentCoins489584.OneSided

/-- A distinct competitor with no more coins forces an actual failed prefix
    and a persistent ray. No corridor exclusion is assumed in this direction. -/
theorem comparison_failure_ray {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k : ℕ) (hpows : ∀ e≤k, 2^e∈S) (U : Multiset ℕ) (es : List ℕ)
    (hU : IsShortest S U.sum U) (hUcard : 1≤U.card) (hUsum : 2^k≤U.sum)
    (hsort : es.Pairwise (· > ·)) (habs : ∀ e∈es, 2^e∉U)
    (hguard : ∀ pre e post, es=pre++e::post → e+U.card+pre.length≤k)
    (T : Multiset ℕ) (hT : IsRep S (U+digitMask es).sum T)
    (hTcard : T.card≤(U+digitMask es).card) (hne : T≠U+digitMask es) :
    ∃ pre e post M, es=pre++e::post ∧ 1≤U.card+pre.length ∧
      U.sum≤M ∧ M≤(U+digitMask es).sum ∧
      ∀ t : ℕ, (R (M+t*2^e)).card≤U.card+pre.length := by
  have hfail : ¬IsShortest S (U+digitMask es).sum (U+digitMask es) := by
    intro hs
    have hTs : IsShortest S (U+digitMask es).sum T :=
      ⟨hT,fun W hW => hTcard.trans (hs.2 W hW)⟩
    exact hne (shortest_unique hu hTs hs)
  obtain ⟨pre,e,post,hsplit,hgood,hbad⟩ := first_nonshortest_prefix es U hU hfail
  let V := U+digitMask pre
  let q := V.card
  have hqcard : q=U.card+pre.length := by simp [q,V]
  have hqpos : 1≤q := by omega
  have heq : e+q≤k := by have hh := hguard pre e post hsplit; omega
  have hem : e∈es := by simp [hsplit]
  have hpre := (descending_split_bounds hsort hsplit).1
  have habsV : 2^e∉V := by
    intro hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · exact habs e hem hm
    · obtain ⟨f,hf,hef⟩ := mem_digitMask.mp hm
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
    rw [←pow_add]
    exact hpows (i+e) (by omega)
  have hpower : 2^q*2^e≤V.sum := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hVs
  have hray : ∀ t : ℕ, (R (V.sum+2^e+t*2^e)).card≤q :=
    rank_step_ray hu R hR V.sum (2^e) q (by positivity) hqpos (by rw [hV])
      hchain hpower (by simpa only [hV] using habsV) hdrop
  have hfull : (U+digitMask es).sum=V.sum+2^e+(digitMask post).sum := by
    rw [hsplit,digitMask_append]
    simp only [digitMask,Multiset.sum_add,Multiset.sum_cons]
    simp only [V,Multiset.sum_add]
    omega
  refine ⟨pre,e,post,V.sum+2^e,hsplit,by omega,?_,by omega,?_⟩
  · have hle : U.sum≤V.sum := by dsimp [V]; simp only [Multiset.sum_add]; omega
    omega
  · simpa only [hqcard] using hray

theorem spaced_sort (P : Finset ℕ) (hp : IndependentCoins489584.Separated.Spaced P) :
    (P.sort (· ≥ ·)).Pairwise (fun a b => b+2≤a) := by
  apply (Finset.sortedGT_sort P).pairwise.imp_of_mem
  intro a b ha hb hab
  have haP := Finset.mem_sort.mp ha
  have hbP := Finset.mem_sort.mp hb
  have hnot : a≠b+1 := by
    intro he
    exact hp b hbP (by simpa only [he] using haP)
  omega

theorem sorted_mask_sum (P : Finset ℕ) :
    (digitMask (P.sort (· ≥ ·))).sum=IndependentCoins489584.Separated.value P := by
  rw [digitMask_sum]
  have hs := List.sum_toFinset (fun e : ℕ => 2^e) (Finset.sort_nodup P (· ≥ ·))
  simpa only [Finset.sort_toFinset,IndependentCoins489584.Separated.value] using hs.symm

theorem spaced_prefix_bound (es pre post : List ℕ) (e L : ℕ)
    (hspace : es.Pairwise (fun a b => b+2≤a)) (hfit : ∀ a∈es, a≤L)
    (hsplit : es=pre++e::post) : e+2*pre.length≤L := by
  induction pre generalizing es L with
  | nil =>
    have he := hfit e (by simp [hsplit])
    simpa using he
  | cons a pre ih =>
    have hshape : es=a::(pre++e::post) := by simpa using hsplit
    have hp := List.pairwise_cons.mp (show (a::(pre++e::post)).Pairwise
      (fun a b => b+2≤a) by simpa only [←hshape] using hspace)
    have ha := hfit a (by simp [hshape])
    have he := hp.1 e (by simp)
    have ht : ∀ b∈pre++e::post, b≤L-2 := by
      intro b hb
      have hh := hp.1 b hb
      omega
    have hh := ih (es:=pre++e::post) (L:=L-2) hp.2 ht rfl
    simp only [List.length_cons]
    omega

theorem spaced_mask_value_lt (es : List ℕ) (L : ℕ)
    (hspace : es.Pairwise (fun a b => b+2≤a)) (hfit : ∀ a∈es, a≤L) :
    3*(digitMask es).sum<4*2^L := by
  induction es generalizing L with
  | nil => simp [digitMask]; positivity
  | cons a tail ih =>
    have hp := List.pairwise_cons.mp hspace
    have ha := hfit a (by simp)
    have hpow : (2:ℕ)^a≤2^L := Nat.pow_le_pow_right (by decide) ha
    cases tail with
    | nil => simp only [digitMask,Multiset.sum_cons,Multiset.sum_zero,add_zero]; nlinarith [Nat.two_pow_pos a]
    | cons b bs =>
      have hab := hp.1 b (by simp)
      have htail : ∀ e∈b::bs, e≤a-2 := by
        intro e he
        have hh := hp.1 e he
        omega
      have hv := ih (a-2) hp.2 htail
      have heq : 4*(2:ℕ)^(a-2)=2^a := by
        calc
          _ = 2^(a-2+2) := by simp only [pow_add]; norm_num; omega
          _ = _ := by congr 1; omega
      simp only [digitMask,Multiset.sum_cons] at hv ⊢
      nlinarith

/-- A separated designated side of two actual coin-center payments yields
    a lower-rank ray, with the sharp 4/3 mask allowance and two-position
    prefix spacing. This is the physical signed-difference interface. -/
theorem spaced_center_comparison_ray {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k K m C D : ℕ) (hpows : ∀ e≤k, 2^e∈S)
    (hCS : C∈S) (hDS : D∈S) (hC : 2^k≤C) (hD : 2^k≤D) (hCD : C≠D)
    (hK : K<k) (hcap : K+m≤k) (es ds : List ℕ)
    (hspace : es.Pairwise (fun a b => b+2≤a))
    (hfit : ∀ e∈es, e≤K) (hfitD : ∀ e∈ds, e≤K)
    (hcount : es.length≤m) (hlong : ds.length≤es.length)
    (hsum : C+(digitMask es).sum=D+(digitMask ds).sum) :
    ∃ M p q : ℕ, 1≤q ∧ q≤m ∧ 2^k≤M ∧
      3*M<3*max C D+4*2^K ∧ p+2*(q-1)≤K ∧
      ∀ t : ℕ, (R (M+t*2^p)).card≤q := by
  let U : Multiset ℕ := {C}
  let V : Multiset ℕ := {D}+digitMask ds
  have hU : IsShortest S U.sum U := by
    simpa [U] using singleton_shortest hCS ((Nat.two_pow_pos k).trans_le hC)
  have hmem (e : ℕ) (he : e≤K) : 2^e∈S := hpows e (by omega)
  have hless (e : ℕ) (he : e≤K) : (2:ℕ)^e<2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have habs : ∀ e∈es, 2^e∉U := by
    intro e he hm
    have heq : 2^e=C := by simpa [U] using hm
    have hh := hless e (hfit e he)
    omega
  have hV : IsRep S (U+digitMask es).sum V := by
    constructor
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · have he : a=D := by simpa using ha
        simpa only [he] using hDS
      · obtain ⟨e,he,rfl⟩ := mem_digitMask.mp ha
        exact hmem e (hfitD e he)
    · simpa [U,V,Multiset.sum_add] using hsum.symm
  have hcard : V.card≤(U+digitMask es).card := by simpa [U,V] using Nat.add_le_add_left hlong 1
  have hne : V≠U+digitMask es := by
    intro heq
    have hd : D∈U+digitMask es := by rw [←heq]; simp [V]
    rcases Multiset.mem_add.mp hd with hd | hd
    · have hdc : D=C := by simpa [U] using hd
      exact hCD hdc.symm
    · obtain ⟨e,he,hde⟩ := mem_digitMask.mp hd
      have hh := hless e (hfit e he)
      omega
  have hguard : ∀ pre e post, es=pre++e::post → e+U.card+pre.length≤k := by
    intro pre e post hs
    have he := hfit e (by simp [hs])
    have hl := congrArg List.length hs
    simp only [List.length_append,List.length_cons] at hl
    simp only [U,Multiset.card_singleton]
    omega
  obtain ⟨pre,p,post,M,hs,hq,hlo,hhi,hray⟩ := comparison_failure_ray hu R hR k hpows U es
    hU (by simp [U]) (by simpa [U] using hC)
    (hspace.imp (fun hh => by omega)) habs hguard V hV hcard hne
  simp only [U,Multiset.card_singleton,Multiset.sum_singleton] at hq hlo hray
  have hl := congrArg List.length hs
  simp only [List.length_append,List.length_cons] at hl
  have hspacing := spaced_prefix_bound es pre post p K hspace hfit hs
  have hvalue := spaced_mask_value_lt es K hspace hfit
  have hsumU : (U+digitMask es).sum=C+(digitMask es).sum := by simp [U]
  have hmax := le_max_left C D
  refine ⟨M,p,1+pre.length,hq,by omega,hC.trans hlo,?_,by omega,hray⟩
  rw [hsumU] at hhi
  nlinarith

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.comparison_failure_ray
#print axioms IndependentCoins489584.RootAssembly.spaced_sort
#print axioms IndependentCoins489584.RootAssembly.sorted_mask_sum
#print axioms IndependentCoins489584.RootAssembly.spaced_prefix_bound
#print axioms IndependentCoins489584.RootAssembly.spaced_mask_value_lt
#print axioms IndependentCoins489584.RootAssembly.spaced_center_comparison_ray
