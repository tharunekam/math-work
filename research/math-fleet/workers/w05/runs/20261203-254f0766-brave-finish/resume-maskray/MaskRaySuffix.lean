
/-!
Extraction of a whole bounded-rank ray from a failed binary-mask payment.
Candidate until its exact source receives a successful kernel receipt.
-/
namespace OMA.CoinMaskRay489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinPredecessor489584

def mask (J : Finset ℕ) : Multiset ℕ := J.val.map (fun i => 2^i)

theorem mask_card (J : Finset ℕ) : (mask J).card = J.card := by
  unfold mask
  rw [Multiset.card_map]
  rfl

theorem mask_rep {S : Set ℕ} {J : Finset ℕ} {k : ℕ}
    (hpows : ∀ i ≤ k, 2^i ∈ S) (hJ : ∀ i ∈ J, i < k) :
    IsRep S (mask J).sum (mask J) := by
  refine ⟨?_, rfl⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
  exact hpows i (Nat.le_of_lt (hJ i (by simpa using hi)))

theorem mask_erase {J : Finset ℕ} {v : ℕ} (hv : v ∈ J) :
    mask J = (2^v) ::ₘ mask (J.erase v) := by
  have he : v ::ₘ (J.erase v).val = J.val := by
    rw [Finset.erase_val]
    exact Multiset.cons_erase (by simpa using hv)
  unfold mask
  rw [← he, Multiset.map_cons]

theorem singleton_shortest {S : Set ℕ} {a : ℕ} (ha : a ∈ S) (hapos : 0 < a) :
    IsShortest S a ({a} : Multiset ℕ) := by
  constructor
  · constructor
    · intro b hb
      have : b = a := by simpa using hb
      exact this ▸ ha
    · simp
  · intro T hT
    have hcard : T.card ≠ 0 := by
      intro hc
      have he : T = 0 := Multiset.card_eq_zero.mp hc
      have hs := hT.2
      rw [he, Multiset.sum_zero] at hs
      omega
    simp only [Multiset.card_singleton]
    omega

/-- A failed payment consisting of one high coin and distinct smaller binary
digits contains a minimal failure whose least digit starts an entire ray.
The resulting height is the cardinality of its surviving mask. -/
theorem failed_mask_ray {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (a k : ℕ) (ha : a ∈ S) (haB : 2^k ≤ a)
    (hpows : ∀ i ≤ k, 2^i ∈ S)
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < k)
    (hfail : (R (a+(mask I).sum)).card < I.card+1) :
    ∃ J : Finset ℕ, J ⊆ I ∧ J.Nonempty ∧
      ∃ v ∈ J, (∀ i ∈ J, v ≤ i) ∧ J.card+v ≤ k ∧
        ∀ t : ℕ, (R (a+(mask J).sum+t*2^v)).card ≤ J.card := by
  classical
  let bad (n : ℕ) : Prop := ∃ J : Finset ℕ,
    J ⊆ I ∧ J.card = n ∧ (R (a+(mask J).sum)).card < n+1
  have hex : ∃ n, bad n := ⟨I.card, I, Finset.Subset.refl _, rfl, hfail⟩
  obtain ⟨J, hJI, hJcard, hJfail⟩ := Nat.find_spec hex
  have haPos : 0 < a := (Nat.pow_pos (by decide : 0 < 2)).trans_le haB
  have hJne : J.Nonempty := by
    by_contra he
    have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hs := (hR a).2 ({a} : Multiset ℕ) (singleton_shortest ha haPos).1
    have ht := (singleton_shortest ha haPos).2 (R a) (hR a).1
    have hc : (R a).card = 1 := by
      simpa only [Multiset.card_singleton] using Nat.le_antisymm hs ht
    simp only [hempty, Finset.card_empty] at hJcard
    have hz : (mask J).sum = 0 := by simp [hempty, mask]
    rw [hz, Nat.add_zero, hc, ← hJcard] at hJfail
    omega
  let v := J.min' hJne
  have hv : v ∈ J := Finset.min'_mem J hJne
  have hvmin : ∀ i ∈ J, v ≤ i := by
    intro i hi
    exact Finset.min'_le J i hi
  have hJk : ∀ i ∈ J, i < k := fun i hi => hI i (hJI hi)
  have hvk : v < k := hJk v hv
  have hqpos : 1 ≤ J.card := Finset.card_pos.mpr hJne
  have hdisj : Disjoint J (Finset.range v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have := hvmin i hi
    have := Finset.mem_range.mp hj
    omega
  have hsub : J ∪ Finset.range v ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_range.mpr (hJk i hi)
    · exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans hvk)
  have hbound : J.card+v ≤ k := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Finset.card_range] at hc
    exact hc
  let D := J.erase v
  let x := a+(mask D).sum
  have hDsub : D ⊆ I := (Finset.erase_subset _ _).trans hJI
  have hDc : D.card+1 = J.card := by
    dsimp [D]
    rw [Finset.card_erase_of_mem hv]
    omega
  have hDshort : IsShortest S x (a ::ₘ mask D) := by
    have hrep : IsRep S x (a ::ₘ mask D) := by
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases Multiset.mem_cons.mp hb with he | hb
        · exact he ▸ ha
        · exact (mask_rep hpows (fun i hi => hI i (hDsub hi))).1 b hb
      · simp [x]
    refine ⟨hrep, ?_⟩
    have hnot : ¬ bad D.card := Nat.find_min hex (by omega)
    have hlow : D.card+1 ≤ (R x).card := by
      by_contra! he
      exact hnot ⟨D, hDsub, rfl, he⟩
    intro T hT
    have hc := (hR x).2 T hT
    rw [Multiset.card_cons, mask_card]
    omega
  have hReq : R x = a ::ₘ mask D := shortest_unique hu (hR x) hDshort
  have hfx : (R x).card = J.card := by
    rw [hReq, Multiset.card_cons, mask_card]
    omega
  have homit : 2^v ∉ R x := by
    rw [hReq]
    intro hm
    rcases Multiset.mem_cons.mp hm with he | hm
    · have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hvk
      omega
    · obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hm
      have hiD : i ∈ D := by simpa using hi
      have hine : i ≠ v := (Finset.mem_erase.mp hiD).1
      have hieq : i = v := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hi | hi
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
          omega
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
          omega
      exact hine hieq
  have hscale : 2^J.card * 2^v ≤ 2^k := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hbound
  have hchain : ∀ i ≤ J.card, 2^i * 2^v ∈ S := by
    intro i hi
    rw [← pow_add]
    exact hpows (i+v) (by omega)
  have hx : 2^J.card * 2^v ≤ x := hscale.trans (haB.trans (Nat.le_add_right _ _))
  have hsum : a+(mask J).sum = x+2^v := by
    rw [mask_erase hv, Multiset.sum_cons]
    dsimp [x, D]
    omega
  have hstep : (R (x+2^v)).card ≤ J.card := by
    rw [← hsum]
    omega
  refine ⟨J, hJI, hJne, v, hv, hvmin, hbound, ?_⟩
  intro t
  rw [hsum]
  exact rank_step_ray hu R hR x (2^v) J.card (Nat.pow_pos (by decide))
    hqpos hfx hchain hx homit hstep t

end OMA.CoinMaskRay489584

#print axioms OMA.CoinMaskRay489584.failed_mask_ray
