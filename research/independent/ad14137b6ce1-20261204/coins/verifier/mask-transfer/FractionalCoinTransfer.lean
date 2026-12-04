import FirstFailedPrefix

/-! Complete quantitative fractional-ray transfer, assembled from the
three local drafting fragments listed below. This exact file is the
compilation unit and receipt-bound source. -/

/- Source section: FractionalMaskBounds.lean -/

namespace IndependentCoins489584.Corridor

open scoped BigOperators

/-- A finite ordered set has an initial segment of every permitted size. -/
theorem exists_initial_subset (T : Finset ℕ) (m : ℕ) (hm : m ≤ T.card) :
    ∃ F : Finset ℕ, F ⊆ T ∧ F.card = m ∧
      ∀ f ∈ F, ∀ e ∈ T, e < f → e ∈ F := by
  induction m generalizing T with
  | zero => exact ⟨∅, by simp, rfl, by simp⟩
  | succ m ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let a := T.min' hne
    have ha : a ∈ T := Finset.min'_mem T hne
    have herase : m ≤ (T.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨F, hsub, hcard, hinitial⟩ := ih (T.erase a) herase
    have hnot : a ∉ F := by
      intro h
      exact (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert a F, ?_, by simp [hnot, hcard], ?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact ha
      · exact (Finset.mem_erase.mp (hsub hf)).2
    · intro f hf e he hef
      by_cases hea : e = a
      · exact Finset.mem_insert.mpr (Or.inl hea)
      rcases Finset.mem_insert.mp hf with rfl | hf
      · have hmin : a ≤ e := Finset.min'_le T e he
        omega
      · exact Finset.mem_insert.mpr (Or.inr
          (hinitial f hf e (Finset.mem_erase.mpr ⟨hea, he⟩) hef))

/-- An anchor and a fractional digit leave enough room to add the first
    missing aligned powers and reach exactly h+1 terms. -/
theorem exists_least_missing_mask (E : Finset ℕ) (r b h : ℕ)
    (hb : 1 ≤ b) (hsize : b + E.card ≤ h)
    (hfrac : ∃ e ∈ E, e < r) :
    ∃ F : Finset ℕ, F.Nonempty ∧ Disjoint E F ∧
      b + E.card + F.card = h+1 ∧
      (∀ f ∈ F, r ≤ f ∧ f < r+(h-1)) ∧
      ∀ f ∈ F, ∀ e, r ≤ e → e < f → e ∈ E ∨ e ∈ F := by
  obtain ⟨e₀, he₀, he₀r⟩ := hfrac
  let I := Finset.Ico r (r+(h-1))
  have hEpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  have hIcard : I.card = h-1 := by simp [I]
  have hinter : E ∩ I ⊆ E.erase e₀ := by
    intro e he
    obtain ⟨heE, heI⟩ := Finset.mem_inter.mp he
    have hre : r ≤ e := (Finset.mem_Ico.mp heI).1
    exact Finset.mem_erase.mpr ⟨by omega, heE⟩
  have hcardInter : (E ∩ I).card ≤ E.card-1 := by
    simpa [Finset.card_erase_of_mem he₀] using Finset.card_le_card hinter
  have hTcard : (I \ E).card = (h-1) - (E ∩ I).card := by
    rw [Finset.card_sdiff, hIcard]
  have havail : h+1-b-E.card ≤ (I \ E).card := by
    rw [hTcard]
    omega
  obtain ⟨F, hsub, hcard, hinitial⟩ :=
    exists_initial_subset (I \ E) (h+1-b-E.card) havail
  have hbound (f : ℕ) (hf : f ∈ F) : r ≤ f ∧ f < r+(h-1) := by
    exact Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hsub hf)).1
  refine ⟨F, Finset.card_pos.mp (by omega), ?_, by omega, hbound, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro f hfE hfF
    exact (Finset.mem_sdiff.mp (hsub hfF)).2 hfE
  · intro f hf e hre hef
    by_cases heE : e ∈ E
    · exact Or.inl heE
    · right
      apply hinitial f hf e
      · apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_Ico.mpr ⟨hre, hef.trans (hbound f hf).2⟩, heE⟩
      · exact hef

theorem dyadic_range_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (2:ℕ)^i) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem dyadic_interval_sum (r n : ℕ) :
    (∑ i ∈ Finset.Ico r (r+n), (2:ℕ)^i) + 2^r = 2^(r+n) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, pow_add]
  rw [← Finset.mul_sum]
  calc
    2^r * (∑ i ∈ Finset.range n, 2^i) + 2^r =
        2^r * ((∑ i ∈ Finset.range n, 2^i) + 1) := by ring
    _ = 2^r * 2^n := by rw [dyadic_range_sum]

theorem dyadic_subset_sum_lt (E : Finset ℕ) (p : ℕ)
    (hbound : ∀ e ∈ E, e < p) :
    (∑ e ∈ E, (2:ℕ)^e) < 2^p := by
  have hsub : E ⊆ Finset.range p := by
    intro e he
    exact Finset.mem_range.mpr (hbound e he)
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun e => (2:ℕ)^e)
  have heq := dyadic_range_sum p
  omega

theorem added_mask_sum_bound (F : Finset ℕ) (r n : ℕ)
    (hbound : ∀ e ∈ F, r ≤ e ∧ e < r+n) :
    (∑ e ∈ F, (2:ℕ)^e) + 2^r ≤ 2^(r+n) := by
  have hsub : F ⊆ Finset.Ico r (r+n) := by
    intro e he
    exact Finset.mem_Ico.mpr (hbound e he)
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun e => (2:ℕ)^e)
  have heq := dyadic_interval_sum r n
  omega

/-- At a descending cut, one surviving added digit pays for every removed
    original digit. Hence the new ray's starting total never moves left. -/
theorem surviving_added_start_bound (E F : Finset ℕ) (p : ℕ)
    (hdisj : Disjoint E F) (hsurv : ∃ f ∈ F, p ≤ f) :
    (∑ e ∈ E, (2:ℕ)^e) ≤
      ∑ e ∈ (E ∪ F).filter (fun e => p ≤ e), (2:ℕ)^e := by
  obtain ⟨f, hf, hpf⟩ := hsurv
  let H := E.filter (fun e => p ≤ e)
  let L := E.filter (fun e => ¬ p ≤ e)
  have hparts : (∑ e ∈ H, (2:ℕ)^e) + (∑ e ∈ L, (2:ℕ)^e) =
      ∑ e ∈ E, (2:ℕ)^e :=
    Finset.sum_filter_add_sum_filter_not E (fun e => p ≤ e) (fun e => 2^e)
  have hlow : (∑ e ∈ L, (2:ℕ)^e) < 2^p := by
    apply dyadic_subset_sum_lt
    intro e he
    have := (Finset.mem_filter.mp he).2
    omega
  have hfnot : f ∉ H := by
    intro h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h).1 hf
  have hsub : insert f H ⊆ (E ∪ F).filter (fun e => p ≤ e) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hf), hpf⟩
    · obtain ⟨heE, hpe⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl heE), hpe⟩
  have hsum := Finset.sum_le_sum_of_subset hsub (f := fun e => (2:ℕ)^e)
  rw [Finset.sum_insert hfnot] at hsum
  have hpow : (2:ℕ)^p ≤ 2^f := Nat.pow_le_pow_right (by decide) hpf
  omega

/-- Filled aligned gaps, together with one fractional digit, force the
    required dimension/rank gain at any descending cut retaining an added
    digit. The exponent form avoids logarithms and natural subtraction. -/
theorem fractional_cut_rank_bound (E F : Finset ℕ) (r b h p : ℕ)
    (hcard : b + (E ∪ F).card = h+1) (hp : p ∈ E ∪ F)
    (hfrac : ∃ e ∈ E, e < r) (hsurv : ∃ f ∈ F, p ≤ f)
    (hfill : ∀ f ∈ F, ∀ e, r ≤ e → e < f → e ∈ E ∨ e ∈ F) :
    b + ((E ∪ F).filter (fun e => p < e)).card ≤ h ∧
      p + (b + ((E ∪ F).filter (fun e => p < e)).card) + 1 ≤ r+h := by
  let G := E ∪ F
  let L := G.filter (fun e => e < p)
  let H := G.filter (fun e => p < e)
  have hpart : G.filter (fun e => ¬ e < p) = insert p H := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, H]
    constructor
    · intro he
      by_cases hep : e = p
      · exact Or.inl hep
      · exact Or.inr ⟨he.1, by omega⟩
    · intro he
      rcases he with rfl | he
      · exact ⟨hp, by omega⟩
      · exact ⟨he.1, by omega⟩
  have hpnot : p ∉ H := by simp [H]
  have hsplit : L.card + (H.card+1) = G.card := by
    have ht := Finset.card_filter_add_card_filter_not (s := G) (fun e => e < p)
    rw [hpart, Finset.card_insert_of_notMem hpnot] at ht
    exact ht
  have hq : b + H.card ≤ h := by change b+G.card = h+1 at hcard; omega
  refine ⟨hq, ?_⟩
  change p+(b+H.card)+1 ≤ r+h
  by_cases hpr : p < r
  · omega
  have hrp : r ≤ p := by omega
  obtain ⟨e₀, he₀, he₀r⟩ := hfrac
  obtain ⟨f, hf, hpf⟩ := hsurv
  have hsub : insert e₀ (Finset.Ico r p) ⊆ L := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl he₀), by omega⟩
    · obtain ⟨hre, hep⟩ := Finset.mem_Ico.mp he
      have hmem : e ∈ G := Finset.mem_union.mpr (hfill f hf e hre (hep.trans_le hpf))
      exact Finset.mem_filter.mpr ⟨hmem, hep⟩
  have hnot : e₀ ∉ Finset.Ico r p := by simp; omega
  have hlower := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Nat.card_Ico] at hlower
  change b+G.card = h+1 at hcard
  omega

end IndependentCoins489584.Corridor

#print axioms IndependentCoins489584.Corridor.exists_initial_subset
#print axioms IndependentCoins489584.Corridor.exists_least_missing_mask
#print axioms IndependentCoins489584.Corridor.dyadic_subset_sum_lt
#print axioms IndependentCoins489584.Corridor.added_mask_sum_bound
#print axioms IndependentCoins489584.Corridor.surviving_added_start_bound
#print axioms IndependentCoins489584.Corridor.fractional_cut_rank_bound

/- Source section: CoinAnchorDecomposition.lean -/

namespace IndependentCoins489584.Corridor

open OMA.S_mo_489584 OMA.CoinMaximum489584
open scoped BigOperators

def coinMask (E : Finset ℕ) : Multiset ℕ := E.val.map (fun e => 2^e)

@[simp] theorem coinMask_card (E : Finset ℕ) : (coinMask E).card = E.card := by
  simp [coinMask]

@[simp] theorem coinMask_sum (E : Finset ℕ) :
    (coinMask E).sum = ∑ e ∈ E, (2:ℕ)^e := rfl

theorem mem_coinMask {a : ℕ} {E : Finset ℕ} :
    a ∈ coinMask E ↔ ∃ e ∈ E, a = 2^e := by
  simp [coinMask, eq_comm]

theorem coinMask_nodup (E : Finset ℕ) : (coinMask E).Nodup := by
  exact Multiset.Nodup.map (Nat.pow_right_injective (by decide)) E.nodup

theorem coinMask_mono {E F : Finset ℕ} (h : E ⊆ F) : coinMask E ≤ coinMask F :=
  Multiset.map_le_map (Finset.val_le_iff.mpr h)

theorem coinMask_insert {E : Finset ℕ} {p : ℕ} (hp : p ∉ E) :
    coinMask (insert p E) = 2^p ::ₘ coinMask E := by
  simp only [coinMask, Finset.insert_val_of_notMem hp, Multiset.map_cons]

theorem digitMask_eq_map (es : List ℕ) :
    digitMask es = (↑es : Multiset ℕ).map (fun e => 2^e) := by
  induction es with
  | nil => simp [digitMask]
  | cons e es ih => simp [digitMask, ih]

theorem digitMask_sort (E : Finset ℕ) : digitMask (E.sort (· ≥ ·)) = coinMask E := by
  rw [digitMask_eq_map]
  simp [coinMask]

/-- Two copies of a coin cannot occur in an optimum if its double is
    itself available. -/
theorem shortest_count_le_one_of_double {S : Set ℕ} {n p : ℕ}
    {M : Multiset ℕ} (hM : IsShortest S n M) (hdouble : 2*p ∈ S) :
    M.count p ≤ 1 := by
  by_contra! hlarge
  have htwo : 2 ≤ M.count p := by omega
  have hsub : Multiset.replicate 2 p ≤ M :=
    Multiset.le_count_iff_replicate_le.mp htwo
  have hshort := shortest_submultiset hM hsub
  have hrep : IsRep S (Multiset.replicate 2 p).sum (2*p ::ₘ 0) := by
    constructor
    · intro a ha
      have hae : a = 2*p := by simpa using ha
      simpa [hae] using hdouble
    · simp [two_mul]
  have hcard := hshort.2 _ hrep
  norm_num at hcard

/-- Below the last available power, every optimal residual is squarefree. -/
theorem shortest_small_nodup {S : Set ℕ} {k n : ℕ} {M : Multiset ℕ}
    (hM : IsShortest S n M) (hpows : ∀ e ≤ k, 2^e ∈ S)
    (hsmall : ∀ a ∈ M, a < 2^k → ∃ e < k, a = 2^e) :
    (M.filter (fun a => a < 2^k)).Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro a
  by_cases ha : a < 2^k
  · rw [Multiset.count_filter_of_pos (p := fun b => b < 2^k) (a := a) (s := M) ha]
    by_cases hm : a ∈ M
    · obtain ⟨e, he, rfl⟩ := hsmall a hm ha
      apply shortest_count_le_one_of_double hM
      rw [← pow_succ']
      exact hpows (e+1) (by omega)
    · simp [Multiset.count_eq_zero.mpr hm]
  · rw [Multiset.count_filter_of_neg (p := fun b => b < 2^k) (a := a) (s := M) ha]
    omega

/-- Any optimum above the binary block has a nonempty large-coin anchor
    and a squarefree set of smaller dyadic exponents. This statement does
    not require a restriction on how many large coins the anchor contains. -/
theorem shortest_anchor_decomposition {S : Set ℕ} {k n : ℕ} {M : Multiset ℕ}
    (hM : IsShortest S n M) (hn : 2^k ≤ n)
    (hpows : ∀ e ≤ k, 2^e ∈ S)
    (hsmall : ∀ a ∈ M, a < 2^k → ∃ e < k, a = 2^e) :
    ∃ U : Multiset ℕ, ∃ E : Finset ℕ,
      M = U + coinMask E ∧ IsShortest S U.sum U ∧
      2^k ≤ U.sum ∧ 1 ≤ U.card ∧
      (∀ a ∈ U, 2^k ≤ a) ∧ (∀ e ∈ E, e < k) ∧
      (∀ e < k, e ∈ E ↔ 2^e ∈ M) := by
  let U := M.filter (fun a => 2^k ≤ a)
  let E := (Finset.range k).filter (fun e => 2^e ∈ M)
  have hEbound (e : ℕ) (he : e ∈ E) : e < k :=
    Finset.mem_range.mp (Finset.mem_filter.mp he).1
  have hsmallEq : M.filter (fun a => a < 2^k) = coinMask E := by
    apply (Multiset.Nodup.ext (shortest_small_nodup hM hpows hsmall)
      (coinMask_nodup E)).mpr
    intro a
    rw [Multiset.mem_filter, mem_coinMask]
    constructor
    · intro ha
      obtain ⟨e, he, hae⟩ := hsmall a ha.1 ha.2
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he, ?_⟩, hae⟩
      simpa [← hae] using ha.1
    · rintro ⟨e, he, rfl⟩
      exact ⟨(Finset.mem_filter.mp he).2,
        Nat.pow_lt_pow_right (by decide) (hEbound e he)⟩
  have hsplit : M = U + coinMask E := by
    have ht := Multiset.filter_add_not (fun a => 2^k ≤ a) M
    simpa only [not_le, hsmallEq] using ht.symm
  have hUshort : IsShortest S U.sum U :=
    shortest_submultiset hM (Multiset.filter_le _ _)
  have hUbound (a : ℕ) (ha : a ∈ U) : 2^k ≤ a := (Multiset.mem_filter.mp ha).2
  have hUne : U ≠ 0 := by
    intro heq
    have hlow : (coinMask E).sum < 2^k := by
      rw [coinMask_sum]
      exact dyadic_subset_sum_lt E k hEbound
    have htotal := hM.1.2
    rw [hsplit, heq, zero_add] at htotal
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hUne
  refine ⟨U, E, hsplit, hUshort, (hUbound a ha).trans (Multiset.le_sum_of_mem ha),
    Multiset.card_pos.mpr hUne, hUbound, hEbound, ?_⟩
  intro e he
  simp [E, he]

/-- A nonoptimal finite mask has a highest failing threshold, whose strict
    upper mask is optimal. This gives the first failure directly as a
    finite-set cut, without choosing or trusting a sorted-list encoding. -/
theorem first_nonshortest_cut {S : Set ℕ} (U : Multiset ℕ) (G : Finset ℕ)
    (hU : IsShortest S U.sum U)
    (hfail : ¬ IsShortest S (U + coinMask G).sum (U + coinMask G)) :
    ∃ p ∈ G,
      IsShortest S (U + coinMask (G.filter (fun e => p < e))).sum
        (U + coinMask (G.filter (fun e => p < e))) ∧
      ¬ IsShortest S (U + coinMask (G.filter (fun e => p ≤ e))).sum
        (U + coinMask (G.filter (fun e => p ≤ e))) := by
  classical
  have hG : G.Nonempty := by
    by_contra hn
    have he : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, coinMask, Finset.empty_val, Multiset.map_zero, add_zero] at hfail
    exact hfail hU
  let Bad := G.filter (fun p =>
    ¬ IsShortest S (U + coinMask (G.filter (fun e => p ≤ e))).sum
      (U + coinMask (G.filter (fun e => p ≤ e))))
  have hmin : G.filter (fun e => G.min' hG ≤ e) = G := by
    apply Finset.filter_eq_self.mpr
    intro e he
    exact Finset.min'_le G e he
  have hminBad : G.min' hG ∈ Bad := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.min'_mem G hG, by simpa only [hmin] using hfail⟩
  have hBad : Bad.Nonempty := ⟨_, hminBad⟩
  let p := Bad.max' hBad
  have hpBad : p ∈ Bad := Finset.max'_mem Bad hBad
  obtain ⟨hpG, hpFail⟩ := Finset.mem_filter.mp hpBad
  refine ⟨p, hpG, ?_, hpFail⟩
  let H := G.filter (fun e => p < e)
  by_cases hH : H.Nonempty
  · let e := H.min' hH
    have heH : e ∈ H := Finset.min'_mem H hH
    obtain ⟨heG, hpe⟩ := Finset.mem_filter.mp heH
    have heCut : G.filter (fun f => e ≤ f) = H := by
      ext f
      simp only [Finset.mem_filter, H]
      constructor
      · intro hf
        exact ⟨hf.1, hpe.trans_le hf.2⟩
      · intro hf
        exact ⟨hf.1, Finset.min'_le H f (Finset.mem_filter.mpr hf)⟩
    by_contra hnot
    have heBad : e ∈ Bad := by
      apply Finset.mem_filter.mpr
      exact ⟨heG, by simpa only [heCut] using hnot⟩
    have hep : e ≤ p := Finset.le_max' Bad e heBad
    omega
  · have hzero : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
    change IsShortest S (U+coinMask H).sum (U+coinMask H)
    simpa [hzero, coinMask] using hU

end IndependentCoins489584.Corridor

#print axioms IndependentCoins489584.Corridor.shortest_count_le_one_of_double
#print axioms IndependentCoins489584.Corridor.shortest_small_nodup
#print axioms IndependentCoins489584.Corridor.shortest_anchor_decomposition
#print axioms IndependentCoins489584.Corridor.first_nonshortest_cut

/- Source section: FractionalTransferBody.lean -/

namespace IndependentCoins489584.Corridor

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinPredecessor489584
open scoped BigOperators

/-- The complete first-failure transfer for an explicit least-missing mask.
    The input rank bound is only at the augmented total; the conclusion is
    an entire ray. No low-ray exclusion is assumed. -/
theorem transfer_from_fractional_masks {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k r h : ℕ) (U : Multiset ℕ) (E F : Finset ℕ)
    (hpows : ∀ e ≤ k, 2^e ∈ S) (hscale : r+h ≤ k)
    (hU : IsShortest S U.sum U) (hUcard : 1 ≤ U.card)
    (hUsum : 2^k ≤ U.sum) (hUlarge : ∀ a ∈ U, 2^k ≤ a)
    (hOriginal : IsShortest S (U+coinMask E).sum (U+coinMask E))
    (hEbound : ∀ e ∈ E, e < k) (hFbound : ∀ e ∈ F, e < k)
    (hdisj : Disjoint E F) (hcard : U.card+(E∪F).card = h+1)
    (hfrac : ∃ e ∈ E, e < r)
    (hfill : ∀ f ∈ F, ∀ e, r ≤ e → e < f → e ∈ E ∨ e ∈ F)
    (hbudget : (R (U+coinMask (E∪F)).sum).card ≤ h) :
    ∃ N p q : ℕ,
      (U+coinMask E).sum ≤ N ∧
      N ≤ (U+coinMask E).sum + (∑ e ∈ F, (2:ℕ)^e) ∧
      1 ≤ q ∧ q ≤ h ∧ p+q+1 ≤ r+h ∧
      ∀ t : ℕ, (R (N+t*2^p)).card ≤ q := by
  classical
  let G := E ∪ F
  have hGbound (e : ℕ) (he : e ∈ G) : e < k := by
    rcases Finset.mem_union.mp he with he | he
    · exact hEbound e he
    · exact hFbound e he
  have hfail : ¬ IsShortest S (U+coinMask G).sum (U+coinMask G) := by
    intro hs
    have hc := hs.2 (R (U+coinMask G).sum) (hR _).1
    simp only [Multiset.card_add, coinMask_card] at hc
    change U.card+G.card = h+1 at hcard
    change (R (U+coinMask G).sum).card ≤ h at hbudget
    omega
  obtain ⟨p, hp, hprev, hbad⟩ := first_nonshortest_cut U G hU hfail
  let H := G.filter (fun e => p < e)
  let C := G.filter (fun e => p ≤ e)
  let V := U + coinMask H
  let q := V.card
  change IsShortest S V.sum V at hprev
  change ¬ IsShortest S (U+coinMask C).sum (U+coinMask C) at hbad
  have hsurv : ∃ f ∈ F, p ≤ f := by
    by_contra! hnone
    have hsub : C ⊆ E := by
      intro e he
      obtain ⟨heG, hpe⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_union.mp heG with heE | heF
      · exact heE
      · have := hnone e heF
        omega
    apply hbad
    exact shortest_submultiset hOriginal (add_le_add (le_refl U) (coinMask_mono hsub))
  have hcut : C = insert p H := by
    ext e
    simp only [C, H, Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro he
      by_cases hep : e = p
      · exact Or.inl hep
      · exact Or.inr ⟨he.1, by omega⟩
    · rintro (rfl | he)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨he.1, he.2.le⟩
  have hpnot : p ∉ H := by simp [H]
  have hcons : U+coinMask C = 2^p ::ₘ V := by
    rw [hcut, coinMask_insert hpnot, Multiset.add_cons]
  have hqcard : q = U.card+H.card := by simp [q, V]
  have hcutBounds := fractional_cut_rank_bound E F r U.card h p hcard hp hfrac hsurv hfill
  have hqle : q ≤ h := by simpa only [hqcard] using hcutBounds.1
  have hdim : p+q+1 ≤ r+h := by simpa only [hqcard] using hcutBounds.2
  have hqpos : 1 ≤ q := by omega
  have hpk : p < k := hGbound p hp
  have hprevEq : R V.sum = V := shortest_unique hu (hR _) hprev
  have hpAbsent : 2^p ∉ V := by
    intro hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · have hlarge := hUlarge (2^p) hm
      have hless := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hpk
      omega
    · obtain ⟨e, he, hpe⟩ := mem_coinMask.mp hm
      have heq : p = e := Nat.pow_right_injective (by decide) hpe
      have := (Finset.mem_filter.mp he).2
      omega
  have hbadCons : ¬ IsShortest S (2^p ::ₘ V).sum (2^p ::ₘ V) := by
    simpa only [hcons] using hbad
  have hrep : IsRep S (2^p ::ₘ V).sum (2^p ::ₘ V) := by
    constructor
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hpows p hpk.le
      · exact hprev.1.1 a ha
    · rfl
  have hdrop : (R (V.sum+2^p)).card ≤ q := by
    have ht := nonshortest_card_lt R hR hrep hbadCons
    simp only [Multiset.sum_cons, Multiset.card_cons] at ht
    simpa only [Nat.add_comm V.sum (2^p)] using Nat.lt_succ_iff.mp ht
  have hVs : 2^k ≤ V.sum := by
    rw [Multiset.sum_add]
    exact hUsum.trans (Nat.le_add_right _ _)
  have hchain (i : ℕ) (hi : i ≤ q) : 2^i * 2^p ∈ S := by
    rw [← pow_add]
    apply hpows
    omega
  have hroom : 2^q * 2^p ≤ V.sum := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hVs
  have hray : ∀ t : ℕ, (R (V.sum+2^p+t*2^p)).card ≤ q :=
    rank_step_ray hu R hR V.sum (2^p) q (by positivity) hqpos
      (by rw [hprevEq]) hchain hroom (by simpa only [hprevEq] using hpAbsent) hdrop
  have hsumCut : V.sum+2^p = (U+coinMask C).sum := by
    rw [hcons]
    simp [Nat.add_comm]
  have hsumLow : (∑ e ∈ E, (2:ℕ)^e) ≤ ∑ e ∈ C, (2:ℕ)^e :=
    surviving_added_start_bound E F p hdisj hsurv
  have hsumHigh : (∑ e ∈ C, (2:ℕ)^e) ≤ ∑ e ∈ G, (2:ℕ)^e :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _) (f := fun e => (2:ℕ)^e)
  have hsumUnion : (∑ e ∈ G, (2:ℕ)^e) =
      (∑ e ∈ E, (2:ℕ)^e) + (∑ e ∈ F, (2:ℕ)^e) := Finset.sum_union hdisj
  refine ⟨V.sum+2^p, p, q, ?_, ?_, hqpos, hqle, hdim, hray⟩
  · rw [hsumCut]
    simp only [Multiset.sum_add, coinMask_sum]
    omega
  · rw [hsumCut]
    simp only [Multiset.sum_add, coinMask_sum]
    omega

/-- A fractional optimum on a bounded-rank dyadic ray yields another whole
    dyadic ray. Its start does not decrease, the rank does not increase,
    and its exponent/rank sum improves by at least one. The precise travel
    bound is stated without truncated subtraction. -/
theorem fractional_ray_transfer {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k r h n : ℕ) (hpows : ∀ e ≤ k, 2^e ∈ S)
    (hscale : r+h ≤ k) (hn : 2^k ≤ n)
    (hsmall : ∀ a ∈ R n, a < 2^k → ∃ e < k, a = 2^e)
    (hfrac : ∃ a ∈ R n, a < 2^r)
    (hray : ∀ t : ℕ, (R (n+t*2^r)).card ≤ h) :
    ∃ N p q : ℕ, n ≤ N ∧ N+2^r ≤ n+2^(r+(h-1)) ∧
      1 ≤ q ∧ q ≤ h ∧ p+q+1 ≤ r+h ∧
      ∀ t : ℕ, (R (N+t*2^p)).card ≤ q := by
  obtain ⟨U, E, hsplit, hU, hUsum, hUcard, hUlarge, hEbound, hEmem⟩ :=
    shortest_anchor_decomposition (hR n) hn hpows hsmall
  have htotal : (U+coinMask E).sum = n := by
    rw [← hsplit]
    exact (hR n).1.2
  have hOriginal : IsShortest S (U+coinMask E).sum (U+coinMask E) := by
    rw [htotal, ← hsplit]
    exact hR n
  have hsize : U.card+E.card ≤ h := by
    have ht := hray 0
    simpa only [zero_mul, add_zero, hsplit, Multiset.card_add, coinMask_card] using ht
  have hEfrac : ∃ e ∈ E, e < r := by
    obtain ⟨a, ha, har⟩ := hfrac
    have hrk : r ≤ k := by omega
    have hak : a < 2^k := har.trans_le (Nat.pow_le_pow_right (by decide) hrk)
    obtain ⟨e, hek, hae⟩ := hsmall a ha hak
    have hem : 2^e ∈ R n := by simpa only [← hae] using ha
    refine ⟨e, (hEmem e hek).mpr hem, ?_⟩
    by_contra! hre
    have ht : (2:ℕ)^r ≤ 2^e := Nat.pow_le_pow_right (by decide) hre
    rw [hae] at har
    omega
  obtain ⟨F, _, hdisj, hcardSum, hFbounds, hfill⟩ :=
    exists_least_missing_mask E r U.card h hUcard hsize hEfrac
  have hcard : U.card+(E∪F).card = h+1 := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  have hFbound (e : ℕ) (he : e ∈ F) : e < k := by
    have ht := (hFbounds e he).2
    omega
  have hdiv : 2^r ∣ ∑ e ∈ F, (2:ℕ)^e := by
    apply Finset.dvd_sum
    intro e he
    exact pow_dvd_pow 2 (hFbounds e he).1
  obtain ⟨t, ht⟩ := hdiv
  have hfullTotal : (U+coinMask (E∪F)).sum = n+t*2^r := by
    simp only [Multiset.sum_add, coinMask_sum] at htotal ⊢
    rw [Finset.sum_union hdisj, ht]
    rw [Nat.mul_comm (2^r) t]
    omega
  have hbudget : (R (U+coinMask (E∪F)).sum).card ≤ h := by
    rw [hfullTotal]
    exact hray t
  obtain ⟨N, p, q, hNlow, hNhigh, hqpos, hqle, hdim, hnewRay⟩ :=
    transfer_from_fractional_masks hu R hR k r h U E F hpows hscale hU
      hUcard hUsum hUlarge hOriginal hEbound hFbound hdisj hcard hEfrac hfill hbudget
  have hsumF := added_mask_sum_bound F r (h-1) hFbounds
  refine ⟨N, p, q, ?_, ?_, hqpos, hqle, hdim, hnewRay⟩
  · simpa only [htotal] using hNlow
  · rw [htotal] at hNhigh
    omega

end IndependentCoins489584.Corridor

#print axioms IndependentCoins489584.Corridor.transfer_from_fractional_masks
#print axioms IndependentCoins489584.Corridor.fractional_ray_transfer

