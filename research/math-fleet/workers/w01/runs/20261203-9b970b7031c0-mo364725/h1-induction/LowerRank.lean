import DenseThree

namespace W01MO364725.LowerRank

open OMA.S_mo_364725 W01MO364725.Dense W01MO364725.GeneralExpansion
open W01MO364725.Stopping W01MO364725.DenseThreeAux
open W01MO364725.DenseParity W01MO364725.DenseThree

/-- Maximality forbids an elementary expansion at any rank up to the dimension. -/
theorem stopped_at_rank {m n k : ℕ} {Y : Finset (Finset (Fin m))}
    (hk : 0 < k) (hkn : k ≤ n) (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (hmax : ∀ Z : Finset (Finset (Fin m)), Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False) :
    Stops (missing Y k) := by
  classical
  intro e hem v hv
  obtain ⟨_, hek, hex⟩ := Finset.mem_filter.mp hem
  by_contra hnone
  have hfacets (x : Fin m) (hxe : x ∈ e) : (insert v e).erase x ∈ Y := by
    by_contra habsent
    have hsize : ((insert v e).erase x).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hxe),
        Finset.card_insert_of_notMem hv, hek]
      omega
    have hvm : v ∈ (insert v e).erase x :=
      Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hxe), Finset.mem_insert_self _ _⟩
    exact hnone ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsize, habsent⟩,
      fun eq => hv (eq ▸ hvm), Finset.erase_subset _ _⟩
  obtain ⟨hss, _, _, hc, hz, hac, _⟩ :=
    expand_free_pair hY hd ha (Finset.card_pos.mp (by omega)) hex hv (by omega) hfacets
  exact hmax _ hss hc hz hac

/-- A stopped rank immediately below an incomplete rank supplies three distinct missing faces. -/
theorem lower_complete {m k : ℕ} {Y : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hu : 2 ≤ m-k) (hY : IsComplex Y)
    (hstop : Stops (missing Y (k-1)))
    (hle : (missing Y k).card ≤ 3*(m-k)-1) :
    ∀ e : Finset (Fin m), e.card = k-1 → e ∈ Y := by
  classical
  intro e he
  by_contra hx
  have hem : e ∈ missing Y (k-1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hx⟩
  have hout : 1 < eᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, he]; omega
  obtain ⟨u, hu', v, hv', huv⟩ := Finset.one_lt_card.mp hout
  have hune := Finset.mem_compl.mp hu'
  have hvne := Finset.mem_compl.mp hv'
  obtain ⟨a, ham, hae, hsuba⟩ := hstop e hem u hune
  obtain ⟨b, hbm, hbe, hsubb⟩ := hstop e hem v hvne
  obtain ⟨_, hac, han⟩ := Finset.mem_filter.mp ham
  obtain ⟨_, hbc, hbn⟩ := Finset.mem_filter.mp hbm
  have hua : u ∈ a := by
    by_contra hno
    apply hae
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro x hxa
    exact (Finset.mem_insert.mp (hsuba hxa)).resolve_left (fun eq => hno (eq ▸ hxa))
  have hab : a ≠ b := by
    intro eq
    exact (Finset.mem_insert.mp (hsubb (eq ▸ hua))).elim huv hune
  have := three_lower_count hk (by omega) hY he hac hbc hx han hbn hae.symm hbe.symm hab
  omega

/-- Any rank with fewer than three times its outside-vertex count missing is complete
in every maximal same-dimensional acyclic extension. -/
theorem complete_at_maximum {m n k : ℕ} {Y : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hu : 2 ≤ m-k) (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y)
    (hmax : ∀ Z : Finset (Finset (Fin m)), Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (hbound : (missing Y k).card < 3*(m-k)) :
    ∀ e : Finset (Fin m), e.card=k → e∈Y := by
  classical
  have hs := stopped_at_rank (k := k) (by omega) hkn hY hd ha hmax
  have hs' := stopped_at_rank (k := k-1) (by omega) (by omega) hY hd ha hmax
  have hl := lower_complete hk hu hY hs' (by omega)
  intro e he
  by_contra he'
  obtain ⟨T,hT,ho⟩ := exists_odd_missing_coface hk ha hl he he'
  have := cost_of_odd hk hu ha hl hs hT ho
  omega

/-- A single extension simultaneously completes every rank satisfying its own density bound. -/
theorem complete_dense_ranks {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ n → 2 ≤ m-k → (missing X k).card < 3*(m-k) →
        ∀ e : Finset (Fin m), e.card=k → e∈Y := by
  classical
  let S := Finset.univ.filter (fun Y : Finset (Finset (Fin m)) =>
    X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have hinit : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, hinit⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  have hstrict (Z : Finset (Finset (Fin m))) (hs : Y ⊂ Z)
      (hc : IsComplex Z) (hz : HasDim Z n) (haZ : Acyclic Z) : False := by
    have hzS : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hXY.trans (Finset.ssubset_iff_subset_ne.mp hs).1, hc, hz, haZ⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (hmax Z hzS)
  refine ⟨Y, hXY, hY, hyd, hya, ?_⟩
  intro k hk hkn hu hbound
  have hsub : missing Y k ⊆ missing X k := by
    intro t ht
    obtain ⟨ht', hc, hmiss⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht', hc, fun hx => hmiss (hXY hx)⟩
  exact complete_at_maximum hk hkn hu hY hyd hya hstrict
    (lt_of_le_of_lt (Finset.card_le_card hsub) hbound)

/-- The codimension-two skeleton obligation holds on its lower-rank dense subfamily. -/
theorem lower_skeleton_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 4 ≤ n) (hm : n+4 ≤ m) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (hbound : (missing X (n-1)).card < 3*(m-n+1)) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Finset (Fin m), e.card=n-1 → e∈Y := by
  obtain ⟨Y,hXY,hY,hyd,hya,hall⟩ := complete_dense_ranks hX hd ha
  exact ⟨Y,hXY,hY,hyd,hya,hall (n-1) (by omega) (by omega) (by omega) (by
    have : m-(n-1)=m-n+1 := by omega
    simpa [this] using hbound)⟩

end W01MO364725.LowerRank
