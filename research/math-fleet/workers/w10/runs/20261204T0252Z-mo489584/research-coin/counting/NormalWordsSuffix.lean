/- Append after ConditionalClassification, WordSandwichSuffix and PermutationWords. -/
namespace OMA.CoinNormalCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinAnalytic489584 OMA.CoinPermutation489584

noncomputable def wordFiber (S : Set ℕ) (p H X n : ℕ) : Finset (Fin H → ℕ) :=
  (orderedPrefix {s | p*s ∈ S} H X).filter (fun w => ∑ i, w i = n)

theorem scaled_word_isRep {S : Set ℕ} {p H n : ℕ} (w : Fin H → ℕ)
    (hS : ∀ i, p*w i ∈ S) (hn : ∑ i, w i = n) :
    IsRep S (p*n) (List.ofFn (fun i => p*w i) : Multiset ℕ) := by
  constructor
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
    exact hS i
  · simp only [Multiset.sum_coe, List.sum_ofFn, ← Finset.mul_sum, hn]

theorem normal_word_perm {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hcard : (R (p*n)).card = H)
    (w : Fin H → ℕ) (hw : w ∈ wordFiber S p H X n) :
    (List.ofFn (fun i => p*w i)).Perm (R (p*n)).toList := by
  obtain ⟨hprefix, hsum⟩ := Finset.mem_filter.mp hw
  obtain ⟨hS, _⟩ := mem_orderedPrefix.mp hprefix
  have hrep := scaled_word_isRep w hS hsum
  have hlen : (List.ofFn (fun i => p*w i) : Multiset ℕ).card = H := by simp
  have hshort : IsShortest S (p*n) (List.ofFn (fun i => p*w i) : Multiset ℕ) := by
    refine ⟨hrep, ?_⟩
    intro T hT
    have h := (hR (p*n)).2 T hT
    omega
  have he := shortest_unique hu hshort (hR (p*n))
  apply Multiset.coe_eq_coe.mp
  simpa only [Multiset.coe_toList] using he

theorem normal_fiber_card_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hp : 0 < p) (hcard : (R (p*n)).card = H) :
    (wordFiber S p H X n).card ≤ H.factorial := by
  have h := card_le_factorial_of_permutations (wordFiber S p H X n)
    (fun w => List.ofFn (fun i => p*w i)) (scaled_ofFn_injective hp)
    (R (p*n)).toList (normal_word_perm hu R hR hcard)
  simpa only [Multiset.length_toList, hcard] using h

theorem normal_fiber_card_eq {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hp : 0 < p) (hnX : n ≤ X)
    (hcard : (R (p*n)).card = H) (hnd : (R (p*n)).Nodup)
    (hpure : ∀ a ∈ R (p*n), p ∣ a) :
    (wordFiber S p H X n).card = H.factorial := by
  classical
  have hlist : (R (p*n)).toList.Nodup := by
    apply Multiset.coe_nodup.mp
    simpa only [Multiset.coe_toList] using hnd
  have hcover (V : List ℕ) (hV : V.Perm (R (p*n)).toList) :
      ∃ w ∈ wordFiber S p H X n, List.ofFn (fun i => p*w i) = V := by
    have hmem (a : ℕ) (ha : a ∈ V) : a ∈ R (p*n) :=
      Multiset.mem_toList.mp (hV.mem_iff.mp ha)
    have hdiv : ∀ a ∈ V, p ∣ a := fun a ha => hpure a (hmem a ha)
    have hlen : (V.map (fun a => a/p)).length = H := by
      rw [List.length_map, hV.length_eq, Multiset.length_toList, hcard]
    obtain ⟨w, hw⟩ := exists_word_of_length (V.map (fun a => a/p)) H hlen
    have hencoded : List.ofFn (fun i => p*w i) = V := by
      calc
        _ = (List.ofFn w).map (fun a => p*a) := by simp [Function.comp_def]
        _ = (V.map (fun a => a/p)).map (fun a => p*a) := by rw [hw]
        _ = V := map_mul_div_eq p V hdiv
    have hs (i : Fin H) : p*w i ∈ S := by
      have hi : p*w i ∈ List.ofFn (fun j => p*w j) := List.mem_ofFn.mpr ⟨i, rfl⟩
      rw [hencoded] at hi
      exact (hR (p*n)).1.1 _ (hmem _ hi)
    have hscale : p * (∑ i, w i) = p*n := by
      calc
        _ = (List.ofFn (fun i => p*w i)).sum := by simp only [List.sum_ofFn, Finset.mul_sum]
        _ = V.sum := by rw [hencoded]
        _ = (R (p*n)).toList.sum := hV.sum_eq
        _ = p*n := by
          change ((R (p*n)).toList : Multiset ℕ).sum = p*n
          rw [Multiset.coe_toList]
          exact (hR (p*n)).1.2
    have hsum : ∑ i, w i = n :=
      (Nat.le_of_mul_le_mul_left hscale.le hp).antisymm
        (Nat.le_of_mul_le_mul_left hscale.ge hp)
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_orderedPrefix.mpr ⟨hs, ?_⟩, hsum⟩, hencoded⟩
    rw [hsum]
    exact hnX
  have he := card_eq_factorial_of_permutations (wordFiber S p H X n)
    (fun w => List.ofFn (fun i => p*w i)) (scaled_ofFn_injective hp)
    (R (p*n)).toList hlist (normal_word_perm hu R hR hcard) hcover
  simpa only [Multiset.length_toList, hcard] using he

end OMA.CoinNormalCount489584

#print axioms OMA.CoinNormalCount489584.scaled_word_isRep
#print axioms OMA.CoinNormalCount489584.normal_word_perm
#print axioms OMA.CoinNormalCount489584.normal_fiber_card_le
#print axioms OMA.CoinNormalCount489584.normal_fiber_card_eq
