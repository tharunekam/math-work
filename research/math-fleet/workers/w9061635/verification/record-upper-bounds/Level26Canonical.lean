import Wilson26NumericCore
import ExplicitRecordUpper

/- The least-product and sorted-support arguments follow the registered
A059958 reduction credited to @anywheredoor. The bound here uses a new
25-factor neighboring pair. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Wilson26Core

open Finset

private abbrev countAt (m : ℕ) : ℕ := (m*(m+1)).primeFactors.card

private theorem smallest_product (T S : Finset ℕ) (B : ℕ)
    (hc : T.card=S.card) (hT : ∀ p∈T,p ≤ B) (hS : ∀ p∈S\T, B ≤ p) :
    (∏ p∈T,p) ≤ ∏ p∈S,p := by
  have hd : (T\S).card = (S\T).card := Finset.card_sdiff_comm hc
  have ha := Finset.prod_le_pow_card (T\S) id B
    (fun p hp => hT p (mem_sdiff.mp hp).1)
  have hb := Finset.pow_card_le_prod (S\T) id B hS
  change (∏ p ∈ T\S,p) ≤ B^(T\S).card at ha
  change B^(S\T).card ≤ (∏ p ∈ S\T,p) at hb
  rw [hd] at ha
  have hmul := Nat.mul_le_mul_right (∏ p∈T∩S,p) (ha.trans hb)
  rw [← prod_union (Finset.disjoint_sdiff_inter T S),sdiff_union_inter] at hmul
  rw [inter_comm T S,← prod_union (Finset.disjoint_sdiff_inter S T),sdiff_union_inter] at hmul
  exact hmul

private theorem lower_product_of_sorted {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (· ≤ ·)) : (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | @cons ys xs a h ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simp
    | cons b tl =>
      have hlen := h.length_le
      have hk : tl.length < xs.length := by simpa using hlen
      apply le_trans _ (ih hs.2)
      rw [List.length_cons, List.take_succ_cons, List.prod_cons,
        List.take_succ_eq_append_getElem hk, List.prod_append, List.prod_singleton]
      rw [mul_comm a]
      exact Nat.mul_le_mul_left _ (hs.1 _ (List.getElem_mem _))
  | cons_cons a h ih =>
    have hs := List.pairwise_cons.mp sorted
    simp only [List.length_cons,List.take_succ_cons,List.prod_cons]
    exact Nat.mul_le_mul_left _ (ih hs.2)

private def first25Primes : Finset ℕ := (range 98).filter Nat.Prime

private theorem first25_product (S : Finset ℕ) (hc : S.card = 25)
    (hS : ∀ p ∈ S, p.Prime) :
    2305567963945518424753102147331756070 ≤ ∏ p ∈ S, p := by
  have hprod : (∏ p ∈ first25Primes, p) = 2305567963945518424753102147331756070 := by
    decide +kernel
  rw [← hprod]
  apply smallest_product first25Primes S 97 (by rw [hc]; decide)
  · intro p hp
    have h := mem_range.mp (mem_filter.mp hp).1
    change p ≤ 97
    omega
  · intro p hp
    obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hp
    have h : ¬p < 98 := fun h => hnot (mem_filter.mpr ⟨mem_range.mpr h,hS p hmem⟩)
    change 97 ≤ p
    omega


private theorem allowed_eq : allowed.toFinset = (range 1766).filter Nat.Prime := by
  have raw : allowed.toFinset = (range 1766).filter (fun p => 2 ≤ p ∧ p.minFac = p) := by
    decide +kernel
  rw [raw]
  ext p
  simp [Nat.prime_def_minFac]

private theorem allowed_sorted : allowed.Pairwise (· ≤ ·) := by decide +kernel

private theorem prime_cap (S : Finset ℕ) (hc : S.card = 26) (hS : ∀ p ∈ S, p.Prime)
    (hP : (∏ p ∈ S, p) ≤ cap) : S ⊆ allowed.toFinset := by
  intro p hp
  rw [allowed_eq]
  have hc25 : (S.erase p).card = 25 := by rw [card_erase_of_mem hp,hc]
  have hh := first25_product (S.erase p) hc25 fun q hq => hS q (mem_of_mem_erase hq)
  have hh' := Nat.mul_le_mul_left p hh
  have he : p*(∏ q ∈ S.erase p, q) = ∏ q ∈ S, q := by
    nth_rw 2 [← insert_erase hp]
    rw [prod_insert (notMem_erase p S)]
  rw [he] at hh'
  have hlimit := hh'.trans hP
  change p*2305567963945518424753102147331756070 ≤ cap at hlimit
  unfold cap witness at hlimit
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hS p hp⟩

private theorem reject_leaf {bound acc q : ℕ} {xs : List ℕ} (ha : 0 < acc) (hq : 0 < q)
    (hCap : acc*q ≤ bound) (h : reject bound xs 0 acc = true) :
    nonsquare (acc*q) = true := by
  have hq' : q ≤ bound/acc := by
    apply (Nat.le_div_iff_mul_le ha).2
    simpa [Nat.mul_comm] using hCap
  have hmem : q-1 ∈ List.range (bound/acc) := by
    apply List.mem_range.mpr
    omega
  simp only [reject, List.all_eq_true] at h
  simpa [Nat.sub_add_cancel hq] using h (q-1) hmem

private theorem reject_sound (bound : ℕ) {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (· ≤ ·)) (acc q : ℕ) (ha : 0 < acc*ys.prod)
    (hq : 0 < q) (hCap : (acc*ys.prod)*q ≤ bound)
    (h : reject bound xs ys.length acc = true) :
    nonsquare ((acc*ys.prod)*q) = true := by
  have hlower : acc*ys.prod ≤ bound := le_trans
    (Nat.le_mul_of_pos_right _ hq) hCap
  induction sub generalizing acc with
  | slnil => simpa using reject_leaf (by simpa using ha) hq (by simpa using hCap) h
  | @cons ys xs a sub ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simpa using reject_leaf (by simpa using ha) hq (by simpa using hCap) h
    | cons y ys =>
      have low := lower_product_of_sorted (List.Sublist.cons a sub) sorted
      have hPrune : ¬bound < acc*((a::xs).take (ys.length+1)).prod :=
        not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans hlower)
      rw [List.length_cons, reject, if_neg hPrune, Bool.and_eq_true] at h
      exact ih hs.2 acc ha hCap h.2 hlower
  | cons_cons a sub ih =>
    have hs := List.pairwise_cons.mp sorted
    have low := lower_product_of_sorted (List.Sublist.cons_cons a sub) sorted
    have hPrune := not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans hlower)
    rw [List.length_cons] at hPrune
    rw [List.length_cons, reject, if_neg hPrune, Bool.and_eq_true] at h
    simp only [List.prod_cons, ← mul_assoc] at ha hCap hlower ⊢
    exact ih hs.2 (acc*a) ha hCap h.1 hlower

/-- A successful bounded check rules out the first crossing of level 26 before
or at the level-25 witness. -/
theorem no_level26_of_reject (checked : reject cap allowed 26 1 = true)
    (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ witness) : countAt m < 26 := by
  by_contra! hn
  obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq hn
  let D := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1
  have hdiv : D ∣ m*(m+1) := (Finset.prod_dvd_prod_of_subset S _ id hs).trans
    (m*(m+1)).prod_primeFactors_dvd
  have hpos : 0 < m*(m+1) := by positivity
  have hu' : m*(m+1) ≤ cap := Nat.mul_le_mul hu (Nat.succ_le_succ hu)
  have hDCap : D ≤ cap := (Nat.le_of_dvd hpos hdiv).trans hu'
  obtain ⟨q,hq⟩ := hdiv
  have hq0 : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hq
    omega
  let ys := S.sort (· ≤ ·)
  have hlen : ys.length = 26 := (S.length_sort _).trans hcard
  have hsprod : ys.prod = D := by
    simpa [ys, D] using (List.prod_toFinset id (S.sort_nodup (· ≤ ·))).symm
  have subset : ys ⊆ allowed := by
    intro p hp
    apply List.mem_toFinset.mp
    exact prime_cap S hcard hS hDCap ((Finset.mem_sort _).mp hp)
  have sub : ys.Sublist allowed := List.sublist_of_subperm_of_pairwise
    ((S.sort_nodup _).subperm subset) (S.pairwise_sort _) allowed_sorted
  have hsquare := reject_sound cap sub allowed_sorted 1 q
    (by rw [one_mul,hsprod]; exact Finset.prod_pos fun p hp => (hS p hp).pos) hq0
    (by rwa [one_mul,hsprod,← hq]) (by rwa [hlen])
  rw [one_mul,hsprod,← hq,nonsquare,decide_eq_true_eq,
    show 4*(m*(m+1))+1=(2*m+1)^2 by ring,Nat.sqrt_eq'] at hsquare
  exact hsquare rfl


end Wilson26Core

namespace Wilson26Core
open OMA.S_oeis_a059958

theorem wilson_at_25_of_search (checked : reject cap allowed 26 1 = true) :
    a 25 = base 25 - 1 := by
  obtain ⟨hpos, hge⟩ := Record23.least_spec 25
  have hb : a 25 ≤ witness := WilsonUpper.upper_25.1
  have hlt := no_level26_of_reject checked (a 25) hpos hb
  apply (Record23.eq_iff_exact 25).mpr
  change ((a 25) * (a 25 + 1)).primeFactors.card = 25
  change ((a 25) * (a 25 + 1)).primeFactors.card < 26 at hlt
  change 25 ≤ ((a 25) * (a 25 + 1)).primeFactors.card at hge
  omega

#print axioms no_level26_of_reject
#print axioms wilson_at_25_of_search
end Wilson26Core
