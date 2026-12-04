import FractionalCoinTransfer

/-! Original-hypothesis and aligned-window reductions for MO489584.
This source proves auxiliary reductions, not the registered root. -/

/- Source section: CoinFirstDeparture.lean -/

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584

theorem exists_shortest_choice {S : Set ℕ} (hu : UniqueSSR S) :
    ∃ R : ℕ → Multiset ℕ, ∀ n, IsShortest S n (R n) := by
  classical
  have hall : ∀ n : ℕ, ∃ M : Multiset ℕ, IsShortest S n M := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact ⟨0, by simp [IsShortest, IsRep]⟩
    · obtain ⟨M, hM, hmin, _⟩ := hu n (by omega)
      exact ⟨M, hM, hmin⟩
  choose R hR using hall
  exact ⟨R, hR⟩

theorem exponent_between_consecutive {j e : ℕ}
    (hlo : (2:ℕ)^j < 2^e) (hhi : (2:ℕ)^e ≤ 2^(j+1)) : e = j+1 := by
  have hje : j < e := by
    by_contra! hej
    have ht : (2:ℕ)^e ≤ 2^j := Nat.pow_le_pow_right (by decide) hej
    omega
  have hej : e ≤ j+1 := by
    by_contra! hje'
    have ht : (2:ℕ)^(j+1) < 2^e := Nat.pow_lt_pow_right (by decide) hje'
    omega
  omega

theorem binary_of_subset {S : Set ℕ} (h1 : 1 ∈ S)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a)
    (hsub : S ⊆ Set.range (fun j : ℕ => 2^j)) :
    S = Set.range (fun j : ℕ => 2^j) := by
  have hpows : ∀ j : ℕ, 2^j ∈ S := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      obtain ⟨b, hb, hlo, hhi⟩ := hg (2^j) ih
      obtain ⟨e, he⟩ := hsub hb
      have hlo' : (2:ℕ)^j < 2^e := by simpa only [he] using hlo
      have hhi' : (2:ℕ)^e ≤ 2^(j+1) := by
        simpa only [he, pow_succ', Nat.mul_comm] using hhi
      have heq := exponent_between_consecutive hlo' hhi'
      simpa only [← he, heq] using hb
  apply Set.Subset.antisymm hsub
  rintro a ⟨j, rfl⟩
  exact hpows j

/-- Under the original positivity, successor and unique-payment hypotheses,
    any nonbinary system has an actual first nonpower between consecutive
    binary powers, with the complete required classification below it. -/
theorem exists_first_departure {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) (hu : UniqueSSR S)
    (hne : S ≠ Set.range (fun j : ℕ => 2^j)) :
    ∃ k A : ℕ, A ∈ S ∧ 2^k < A ∧ A < 2^(k+1) ∧
      (∀ e ≤ k, 2^e ∈ S) ∧
      ∀ c ∈ S, c < A → ∃ e ≤ k, c = 2^e := by
  classical
  obtain ⟨M, hM, _, _⟩ := hu 1 (by decide)
  have h1 : 1 ∈ S := one_mem_of_positive_rep hpos hM
  have hextra : ∃ a : ℕ, a ∈ S ∧ a ∉ Set.range (fun j : ℕ => 2^j) := by
    by_contra! hall
    exact hne (binary_of_subset h1 hg hall)
  let A := Nat.find hextra
  have hA : A ∈ S ∧ A ∉ Set.range (fun j : ℕ => 2^j) := Nat.find_spec hextra
  have hApos := hpos A hA.1
  have hmin (c : ℕ) (hc : c < A) (hcS : c ∈ S) :
      ∃ e : ℕ, c = 2^e := by
    have hcin : c ∈ Set.range (fun j : ℕ => 2^j) := by
      by_contra hnot
      exact Nat.find_min hextra hc ⟨hcS, hnot⟩
    obtain ⟨e, he⟩ := hcin
    exact ⟨e, he.symm⟩
  let k := Nat.log 2 A
  have hlo : 2^k < A := by
    have hle : 2^k ≤ A := Nat.pow_log_le_self 2 (by omega)
    have hnot : 2^k ≠ A := fun he => hA.2 ⟨k, he⟩
    omega
  have hhi : A < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) A
  have hpows : ∀ e ≤ k, 2^e ∈ S := by
    intro e
    induction e with
    | zero => intro _; simpa using h1
    | succ e ih =>
      intro hek
      obtain ⟨b, hb, heb, hupper⟩ := hg (2^e) (ih (by omega))
      have hbe : b ≤ 2^(e+1) := by simpa only [pow_succ', Nat.mul_comm] using hupper
      have hbA : b < A :=
        (hbe.trans (Nat.pow_le_pow_right (by decide) hek)).trans_lt hlo
      obtain ⟨j, hbj⟩ := hmin b hbA hb
      have heq : j = e+1 := exponent_between_consecutive
        (by simpa only [hbj] using heb) (by simpa only [hbj] using hbe)
      simpa only [hbj, heq] using hb
  refine ⟨k, A, hA.1, hlo, hhi, hpows, ?_⟩
  intro c hcS hcA
  obtain ⟨e, he⟩ := hmin c hcA hcS
  refine ⟨e, ?_, he⟩
  by_contra! hke
  have hk1 : k+1 ≤ e := by omega
  have ht : (2:ℕ)^(k+1) ≤ 2^e := Nat.pow_le_pow_right (by decide) hk1
  omega

/-- Normalize a first offset into an odd word at a genuine dyadic scale.
    The resulting word's terminal power remains within the binary prefix. -/
theorem departure_odd_scale (k A : ℕ) (hlo : 2^k < A) (hhi : A < 2^(k+1)) :
    ∃ r u L : ℕ, Odd u ∧ 0 < u ∧ 1 ≤ L ∧
      A = 2^k+u*2^r ∧ 2^(L-1) ≤ u ∧ u < 2^L ∧ L+r ≤ k := by
  obtain ⟨r, u, hu, hfac⟩ :=
    Nat.exists_eq_two_pow_mul_odd (by omega : A-2^k ≠ 0)
  have hAeq : A = 2^k+u*2^r := by
    have hsub := Nat.sub_add_cancel hlo.le
    rw [hfac, Nat.mul_comm (2^r) u] at hsub
    omega
  have hupos : 0 < u := by
    by_contra! hu0
    have he : u = 0 := by omega
    rw [he, zero_mul, add_zero] at hAeq
    omega
  have hprod : u*2^r < 2^k := by
    rw [pow_succ'] at hhi
    omega
  let L := Nat.log 2 u+1
  have hlog : 2^(Nat.log 2 u) ≤ u := Nat.pow_log_le_self 2 (by omega)
  have hword : u < 2^L := Nat.lt_pow_succ_log_self (by decide) u
  have hscale : L+r ≤ k := by
    have hmul := Nat.mul_le_mul_right (2^r) hlog
    rw [← pow_add] at hmul
    have hlt : 2^(Nat.log 2 u+r) < 2^k := hmul.trans_lt hprod
    have hexp : Nat.log 2 u+r < k := by
      by_contra! hbad
      have ht : (2:ℕ)^k ≤ 2^(Nat.log 2 u+r) := Nat.pow_le_pow_right (by decide) hbad
      omega
    dsimp [L]
    omega
  refine ⟨r, u, L, hu, hupos, by dsimp [L]; omega, hAeq, ?_, hword, hscale⟩
  simpa [L] using hlog

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.exists_shortest_choice
#print axioms IndependentCoins489584.RootAssembly.exists_first_departure
#print axioms IndependentCoins489584.RootAssembly.departure_odd_scale

/- Source section: AlignedCoinCover.lean -/

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584
open IndependentCoins489584.Corridor

private theorem scaled_exponents_of_multiset (T : Multiset ℕ) (Q s : ℕ)
    (hex : ∀ a ∈ T, ∃ e ≤ s, a = Q*2^e) :
    ∃ E : Multiset ℕ, (∀ e ∈ E, e ≤ s) ∧ E.card = T.card ∧
      T = E.map (fun e => Q*2^e) := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl, rfl⟩
  | @cons a T ih =>
    obtain ⟨e, he, hae⟩ := hex a (by simp)
    obtain ⟨E, hE, hc, hT⟩ := ih (fun b hb => hex b (by simp [hb]))
    refine ⟨e ::ₘ E, ?_, by simp [hc], ?_⟩
    · intro f hf
      rcases Multiset.mem_cons.mp hf with rfl | hf
      · exact he
      · exact hE f hf
    · simp only [Multiset.map_cons, ← hae, ← hT]

private theorem scaled_power_sum (E : Multiset ℕ) (Q : ℕ) :
    (E.map (fun e => Q*2^e)).sum = Q*(E.map (fun e => 2^e)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | @cons e E ih => simp [ih, mul_add]

/-- Every aligned optimum in the one-high-coin window gives one actual
    center and a bounded-cardinality multiset of scaled binary exponents.
    This is the interface from the coin hypotheses to the finite residual
    alphabet used by the covering certificates. -/
theorem aligned_center_decomposition {S : Set ℕ} (k A r n h : ℕ)
    (M : Multiset ℕ) (hM : IsShortest S n M)
    (hpows : ∀ e ≤ k, 2^e ∈ S)
    (hbelow : ∀ c ∈ S, c < A → ∃ e ≤ k, c = 2^e)
    (hBA : 2^k < A) (hnlo : 2^k ≤ n) (hnhi : n < 2*A) (hrk : r ≤ k)
    (haligned : ∀ a ∈ M, 2^r ≤ a) (hlen : M.card ≤ h) :
    ∃ C : ℕ, C ∈ S ∧ 2^k ≤ C ∧ ∃ E : Multiset ℕ,
      (∀ e ∈ E, e ≤ k-r) ∧ E.card ≤ h-1 ∧
      n = C+2^r*(E.map (fun e => 2^e)).sum := by
  have hsmall (a : ℕ) (ha : a ∈ M) (halt : a < 2^k) :
      ∃ e < k, a = 2^e := by
    obtain ⟨e, hek, hae⟩ := hbelow a (hM.1.1 a ha) (halt.trans hBA)
    refine ⟨e, ?_, hae⟩
    by_contra! hke
    have ht : (2:ℕ)^k ≤ 2^e := Nat.pow_le_pow_right (by decide) hke
    omega
  obtain ⟨U, _, hsplit, _, _, hUcard, hUlarge, _, _⟩ :=
    shortest_anchor_decomposition hM hnlo hpows hsmall
  obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp hUcard
  have huM : u ∈ M := by
    rw [hsplit]
    exact Multiset.mem_add.mpr (Or.inl hu)
  have hne : M.toFinset.Nonempty := ⟨u, Multiset.mem_toFinset.mpr huM⟩
  let C := M.toFinset.max' hne
  have hC : C ∈ M := Multiset.mem_toFinset.mp (Finset.max'_mem M.toFinset hne)
  have hmax (a : ℕ) (ha : a ∈ M) : a ≤ C :=
    Finset.le_max' M.toFinset a (Multiset.mem_toFinset.mpr ha)
  have hCB : 2^k ≤ C := (hUlarge u hu).trans (hmax u huM)
  let T := M.erase C
  have hsplitC : M = C ::ₘ T := (Multiset.cons_erase hC).symm
  have htotal : n = C+T.sum := by
    have ht := hM.1.2
    rw [hsplitC, Multiset.sum_cons] at ht
    exact ht.symm
  have hTmem (a : ℕ) (ha : a ∈ T) : a ∈ M := by
    rw [hsplitC]
    exact Multiset.mem_cons.mpr (Or.inr ha)
  have hTbound (a : ℕ) (ha : a ∈ T) : a ≤ 2^k := by
    by_contra! hlarge
    have hAM : A ≤ a := by
      by_contra! haA
      obtain ⟨e, hek, hae⟩ := hbelow a (hM.1.1 a (hTmem a ha)) haA
      have ht : (2:ℕ)^e ≤ 2^k := Nat.pow_le_pow_right (by decide) hek
      omega
    have hAC : A ≤ C := hAM.trans (hmax a (hTmem a ha))
    have hasum : a ≤ T.sum := Multiset.le_sum_of_mem ha
    omega
  have hex (a : ℕ) (ha : a ∈ T) : ∃ e ≤ k-r, a = 2^r*2^e := by
    have haM := hTmem a ha
    obtain ⟨j, hjk, haj⟩ := hbelow a (hM.1.1 a haM) ((hTbound a ha).trans_lt hBA)
    have hrj : r ≤ j := by
      by_contra! hjr
      have ht : (2:ℕ)^j < 2^r := Nat.pow_lt_pow_right (by decide) hjr
      have ht' := haligned a haM
      omega
    refine ⟨j-r, Nat.sub_le_sub_right hjk r, ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hrj]
    exact haj
  obtain ⟨E, hE, hcard, hTE⟩ := scaled_exponents_of_multiset T (2^r) (k-r) hex
  refine ⟨C, hM.1.1 C hC, hCB, E, hE, ?_, ?_⟩
  · have ht := congrArg Multiset.card hsplitC
    simp only [Multiset.card_cons] at ht
    omega
  · rw [htotal, hTE, scaled_power_sum]

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.aligned_center_decomposition

