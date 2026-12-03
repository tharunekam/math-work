import OMAStatements.S_oeis_a379773

/-!
The divisor-count identity and prime/exponent rearrangement below are from xor2k,
canonical PR #113447, proof blob at head 6ff3c495df1585d5683b918829c3a394b5e7ce78.
Only unrestricted lemmas used by the tail proof are imported here.
-/
namespace A379773.RecordTools
open OMA.S_oeis_a379773

def zipPow (ps es : List ℕ) : ℕ := (List.zipWith (· ^ ·) ps es).prod
def formulaCount (L : List ℕ) : ℕ :=
  L.prod + (L.map (· / 2)).prod - (L.map (· - 1)).prod - (L.map (fun e => e / 2 + 1)).prod

/-! ### Part 1: Closed-form formula for `count k` -/

private lemma rad_dvd_iff {d q : ℕ} :
    rad d ∣ q ↔ ∀ p ∈ d.primeFactors, p ∣ q := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
  · intro h
    unfold rad
    exact Finset.prod_primes_dvd q (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h

private lemma factorization_add_div {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) (p : ℕ) :
    d.factorization p + (k / d).factorization p = k.factorization p := by
  have hd0 : d ≠ 0 := by
    intro h0; subst h0; simp at hd; omega
  have hq0 : k / d ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hd
    rw [h0, mul_zero] at this
    omega
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd
  have hf := Nat.factorization_mul hd0 hq0
  rw [hmul] at hf
  simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hf) p |>.symm

private lemma rad_dvd_div_iff {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    rad d ∣ k / d ↔ ∀ p ∈ k.primeFactors, d.factorization p < k.factorization p := by
  have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; omega
  have hq0 : k / d ≠ 0 := by
    intro h0; have := Nat.mul_div_cancel' hd; rw [h0, mul_zero] at this; omega
  rw [rad_dvd_iff]
  constructor
  · intro h p hp
    have hkp : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    by_cases hdp : d.factorization p = 0
    · omega
    · have hp_d : p ∈ d.primeFactors := Finsupp.mem_support_iff.mpr hdp
      have hp_dvd_q : p ∣ k / d := h p hp_d
      have hqp : 0 < (k / d).factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hq0 hp_dvd_q
      have hsum := factorization_add_div hk hd p
      omega
  · intro h p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_k : p ∈ k.primeFactors :=
      Nat.primeFactors_mono hd (Nat.ne_of_gt hk) hp
    have hlt := h p hp_k
    have hsum := factorization_add_div hk hd p
    have hqp : 0 < (k / d).factorization p := by omega
    exact (Nat.Prime.dvd_iff_one_le_factorization hp_prime hq0).mpr hqp

private lemma rad_div_dvd_iff {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    rad (k / d) ∣ d ↔ ∀ p ∈ k.primeFactors, 0 < d.factorization p := by
  have hq_dvd : k / d ∣ k := Nat.div_dvd_of_dvd hd
  have hdiv : k / (k / d) = d := Nat.div_div_self hd (Nat.ne_of_gt hk)
  have hiff := rad_dvd_div_iff hk hq_dvd
  rw [hdiv] at hiff
  rw [hiff]
  constructor <;> intro h p hp <;> have hsum := factorization_add_div hk hd p <;>
    have hlt := h p hp <;> omega

private abbrev condG (k d : ℕ) : Prop :=
  Nat.gcd d (k / d) ≠ 1 ∧ Nat.gcd d (k / d) ≠ d ∧ Nat.gcd d (k / d) ≠ k / d

private abbrev condA (k d : ℕ) : Prop :=
  rad d ∣ k / d ∧ ¬ rad (k / d) ∣ d

private abbrev condB (k d : ℕ) : Prop :=
  rad (k / d) ∣ d ∧ ¬ rad d ∣ k / d

private lemma count_eq_card_T {k : ℕ} :
    count k = (k.divisors.filter (fun d => condG k d ∧ condA k d)).card := by
  unfold count
  refine Finset.card_bij
    (fun d _ => if condA k d then d else k / d)
    (fun d hd => ?_)
    (fun d1 hd1 d2 hd2 heq => ?_)
    (fun d hd => ?_)
  · simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hd_dvd, hk0⟩, hlt, h1, h2, h3, hAB⟩
    by_cases hA : condA k d
    · rw [if_pos hA]
      exact ⟨⟨hd_dvd, hk0⟩, ⟨h1, h2, h3⟩, hA⟩
    · rw [if_neg hA]
      have hB : condB k d := hAB.resolve_left hA
      have hdiv : k / (k / d) = d := Nat.div_div_self hd_dvd hk0
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hk0⟩, ?_, ?_⟩
      · unfold condG
        rw [hdiv, Nat.gcd_comm]
        exact ⟨h1, h3, h2⟩
      · unfold condA
        rw [hdiv]
        exact hB
  · simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    rcases hd1 with ⟨⟨hd1_dvd, hk0⟩, hlt1, _, _, _, hAB1⟩
    rcases hd2 with ⟨⟨hd2_dvd, _⟩, hlt2, _, _, _, hAB2⟩
    by_cases hA1 : condA k d1 <;> by_cases hA2 : condA k d2
    · rw [if_pos hA1, if_pos hA2] at heq; exact heq
    · rw [if_pos hA1, if_neg hA2] at heq
      have hdiv2 : k / (k / d2) = d2 := Nat.div_div_self hd2_dvd hk0
      have : k / d1 = d2 := by rw [heq, hdiv2]
      omega
    · rw [if_neg hA1, if_pos hA2] at heq
      have hdiv1 : k / (k / d1) = d1 := Nat.div_div_self hd1_dvd hk0
      have : k / d2 = d1 := by rw [← heq, hdiv1]
      omega
    · rw [if_neg hA1, if_neg hA2] at heq
      have hdiv1 : k / (k / d1) = d1 := Nat.div_div_self hd1_dvd hk0
      have hdiv2 : k / (k / d2) = d2 := Nat.div_div_self hd2_dvd hk0
      rw [← hdiv1, heq, hdiv2]
  · simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hd_dvd, hk0⟩, ⟨h1, h2, h3⟩, hA⟩
    have hne : d ≠ k / d := by
      intro heq
      rcases hA with ⟨hr1, hr2⟩
      rw [← heq] at hr1 hr2
      exact hr2 hr1
    by_cases hlt : d < k / d
    · refine ⟨d, ?_, by simp [hA]⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hd_dvd, hk0⟩, hlt, h1, h2, h3, Or.inl hA⟩
    · have hgt : k / d < d := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
      have hdiv : k / (k / d) = d := Nat.div_div_self hd_dvd hk0
      have hB : condB k (k / d) := by unfold condB; rw [hdiv]; exact hA
      have hnotA : ¬ condA k (k / d) := by
        intro hAk; exact hAk.2 hB.1
      refine ⟨k / d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hk0⟩, ?_, ?_, ?_, ?_, Or.inr hB⟩
        · rw [hdiv]; exact hgt
        · rw [hdiv, Nat.gcd_comm]; exact h1
        · rw [hdiv, Nat.gcd_comm]; exact h3
        · rw [hdiv, Nat.gcd_comm]; exact h2
      · simp [hnotA, hdiv]

private lemma mem_T_iff {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    (condG k d ∧ condA k d) ↔
      (∀ p ∈ k.primeFactors, d.factorization p < k.factorization p) ∧
      (∃ p ∈ k.primeFactors, d.factorization p = 0) ∧
      (∃ p ∈ k.primeFactors, k.factorization p < 2 * d.factorization p) := by
  have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; omega
  have hq0 : k / d ≠ 0 := by
    intro h0; have := Nat.mul_div_cancel' hd; rw [h0, mul_zero] at this; omega
  have hq_dvd : k / d ∣ k := Nat.div_dvd_of_dvd hd
  constructor
  · rintro ⟨⟨_, hg2, _⟩, hA1, hA2⟩
    have hlt : ∀ p ∈ k.primeFactors, d.factorization p < k.factorization p :=
      (rad_dvd_div_iff hk hd).mp hA1
    have hex0 : ∃ p ∈ k.primeFactors, d.factorization p = 0 := by
      rw [rad_div_dvd_iff hk hd] at hA2
      push Not at hA2
      rcases hA2 with ⟨p, hp, hle⟩
      exact ⟨p, hp, Nat.eq_zero_of_le_zero hle⟩
    have hndvd : ¬ d ∣ k / d := by
      intro hdvd
      exact hg2 (Nat.gcd_eq_left hdvd)
    rw [← Nat.factorization_le_iff_dvd hd0 hq0] at hndvd
    have hex2 : ∃ p ∈ k.primeFactors, k.factorization p < 2 * d.factorization p := by
      rw [Finsupp.le_def] at hndvd
      push Not at hndvd
      rcases hndvd with ⟨p, hp⟩
      have hdp : d.factorization p ≠ 0 := by omega
      have hp_k : p ∈ k.primeFactors :=
        Nat.primeFactors_mono hd (Nat.ne_of_gt hk) (Finsupp.mem_support_iff.mpr hdp)
      have hsum := factorization_add_div hk hd p
      exact ⟨p, hp_k, by omega⟩
    exact ⟨hlt, hex0, hex2⟩
  · rintro ⟨hlt, ⟨p0, hp0, hdp0⟩, ⟨p1, hp1, hdp1⟩⟩
    have hA1 : rad d ∣ k / d := (rad_dvd_div_iff hk hd).mpr hlt
    have hA2 : ¬ rad (k / d) ∣ d := by
      rw [rad_div_dvd_iff hk hd]
      intro hall
      have := hall p0 hp0
      omega
    have hg3 : Nat.gcd d (k / d) ≠ k / d := by
      intro heq
      have hqd : k / d ∣ d := Nat.gcd_eq_right_iff_dvd.mp heq
      have hle := (Nat.factorization_le_iff_dvd hq0 hd0).mpr hqd p0
      have hsum := factorization_add_div hk hd p0
      have hkp0 : 0 < k.factorization p0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp0)
      omega
    have hg2 : Nat.gcd d (k / d) ≠ d := by
      intro heq
      have hdq : d ∣ k / d := Nat.gcd_eq_left_iff_dvd.mp heq
      have hle := (Nat.factorization_le_iff_dvd hd0 hq0).mpr hdq p1
      have hsum := factorization_add_div hk hd p1
      omega
    have hg1 : Nat.gcd d (k / d) ≠ 1 := by
      have hp1_prime : p1.Prime := Nat.prime_of_mem_primeFactors hp1
      have hlt1 := hlt p1 hp1
      have hsum1 := factorization_add_div hk hd p1
      have hp1_d : p1 ∣ d :=
        (Nat.Prime.dvd_iff_one_le_factorization hp1_prime hd0).mpr (by omega)
      have hp1_q : p1 ∣ k / d :=
        (Nat.Prime.dvd_iff_one_le_factorization hp1_prime hq0).mpr (by omega)
      have hp1_g : p1 ∣ Nat.gcd d (k / d) := Nat.dvd_gcd hp1_d hp1_q
      intro h1
      rw [h1] at hp1_g
      exact hp1_prime.not_dvd_one hp1_g
    exact ⟨⟨hg1, hg2, hg3⟩, hA1, hA2⟩

private lemma count_eq_formula {k : ℕ} (hk : 0 < k) :
    count k + (∏ p ∈ k.primeFactors, (k.factorization p - 1)) +
      (∏ p ∈ k.primeFactors, (k.factorization p / 2 + 1)) =
    (∏ p ∈ k.primeFactors, k.factorization p) +
      (∏ p ∈ k.primeFactors, (k.factorization p / 2)) := by
  let P := k.primeFactors
  let e : ℕ → ℕ := fun p => k.factorization p
  let U := P.pi (fun p => Finset.range (e p))
  let U1 := P.pi (fun p => Finset.Ico 1 (e p))
  let U2 := P.pi (fun p => Finset.range (e p / 2 + 1))
  have hT_card : count k = (U \ (U1 ∪ U2)).card := by
    rw [count_eq_card_T]
    refine Finset.card_bij
      (fun d _ => fun p _ => d.factorization p)
      (fun d hd => ?_)
      (fun d1 hd1 d2 hd2 heq => ?_)
      (fun g hg => ?_)
    · simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hGA⟩
      rw [mem_T_iff hk hd_dvd] at hGA
      rcases hGA with ⟨hlt, ⟨p0, hp0, hdp0⟩, ⟨p1, hp1, hdp1⟩⟩
      simp only [Finset.mem_sdiff, Finset.mem_union, U, U1, U2, Finset.mem_pi, Finset.mem_range,
        Finset.mem_Ico]
      refine ⟨fun p hp => hlt p hp, ?_⟩
      rintro (h1 | h2)
      · have := (h1 p0 hp0).1; omega
      · have := h2 p1 hp1; dsimp only [e] at this; omega
    · simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have hd1_0 : d1 ≠ 0 := by intro h0; subst h0; simp at hd1
      have hd2_0 : d2 ≠ 0 := by intro h0; subst h0; simp at hd2
      refine Nat.eq_of_factorization_eq hd1_0 hd2_0 (fun p => ?_)
      by_cases hp : p ∈ P
      · exact congrFun (congrFun heq p) hp
      · have h1 : d1.factorization p = 0 := by
          by_contra hne
          exact hp (Nat.primeFactors_mono hd1.1.1 (Nat.ne_of_gt hk) (Finsupp.mem_support_iff.mpr hne))
        have h2 : d2.factorization p = 0 := by
          by_contra hne
          exact hp (Nat.primeFactors_mono hd2.1.1 (Nat.ne_of_gt hk) (Finsupp.mem_support_iff.mpr hne))
        rw [h1, h2]
    · simp only [Finset.mem_sdiff, Finset.mem_union, U, U1, U2, Finset.mem_pi, Finset.mem_range,
        Finset.mem_Ico] at hg
      rcases hg with ⟨hgU, hgNot⟩
      push Not at hgNot
      rcases hgNot with ⟨⟨p0, hp0, hp0_bad⟩, ⟨p1, hp1, hp1_bad⟩⟩
      let d : ℕ := ∏ x ∈ P.attach, x.1 ^ g x.1 x.2
      have hd_pos : 0 < d := by
        refine Finset.prod_pos (fun x _ => ?_)
        exact pow_pos (Nat.prime_of_mem_primeFactors x.2).pos _
      have hd_fac : ∀ p, d.factorization p = if hp : p ∈ P then g p hp else 0 := by
        intro p
        have hnz : ∀ x ∈ P.attach, x.1 ^ g x.1 x.2 ≠ 0 := fun x _ =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors x.2).ne_zero
        have hf := Nat.factorization_prod hnz
        change (∏ x ∈ P.attach, x.1 ^ g x.1 x.2).factorization p = _
        rw [hf, Finsupp.finsetSum_apply]
        have hterm : ∀ x ∈ P.attach, (x.1 ^ g x.1 x.2).factorization p = if x.1 = p then g x.1 x.2 else 0 := by
          intro x _
          rw [(Nat.prime_of_mem_primeFactors x.2).factorization_pow, Finsupp.single_apply]
        rw [Finset.sum_congr rfl hterm]
        by_cases hp : p ∈ P
        · rw [dif_pos hp]
          rw [Finset.sum_eq_single ⟨p, hp⟩]
          · simp
          · intro x _ hne
            have hne1 : x.1 ≠ p := fun h => hne (Subtype.ext h)
            simp [hne1]
          · intro hmem; exact (hmem (Finset.mem_attach _ _)).elim
        · rw [dif_neg hp]
          refine Finset.sum_eq_zero (fun x _ => ?_)
          have hne1 : x.1 ≠ p := fun h => hp (h ▸ x.2)
          simp [hne1]
      have hd_dvd : d ∣ k := by
        rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hd_pos) (Nat.ne_of_gt hk)]
        intro p
        rw [hd_fac p]
        split_ifs with hp
        · exact le_of_lt (hgU p hp)
        · exact Nat.zero_le _
      refine ⟨d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨hd_dvd, Nat.ne_of_gt hk⟩, (mem_T_iff hk hd_dvd).mpr ?_⟩
        refine ⟨fun p hp => by rw [hd_fac p, dif_pos hp]; exact hgU p hp, ?_, ?_⟩
        · refine ⟨p0, hp0, ?_⟩
          rw [hd_fac p0, dif_pos hp0]
          have hlt0 := hgU p0 hp0
          dsimp only [e] at hlt0 hp0_bad
          omega
        · refine ⟨p1, hp1, ?_⟩
          rw [hd_fac p1, dif_pos hp1]
          dsimp only [e] at hp1_bad
          omega
      · funext p hp
        rw [hd_fac p, dif_pos hp]
  have hU1_sub : U1 ⊆ U := by
    intro f hf
    simp only [U, U1, Finset.mem_pi, Finset.mem_Ico, Finset.mem_range] at hf ⊢
    exact fun p hp => (hf p hp).2
  have hU2_sub : U2 ⊆ U := by
    intro f hf
    simp only [U, U2, Finset.mem_pi, Finset.mem_range] at hf ⊢
    intro p hp
    have hkp : 0 < e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have := hf p hp
    omega
  have hU12_sub : U1 ∪ U2 ⊆ U := Finset.union_subset hU1_sub hU2_sub
  have hU12_inter : U1 ∩ U2 = P.pi (fun p => Finset.Ico 1 (e p / 2 + 1)) := by
    ext f
    simp only [Finset.mem_inter, U1, U2, Finset.mem_pi, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩ p hp
      exact ⟨(h1 p hp).1, h2 p hp⟩
    · intro h
      refine ⟨fun p hp => ⟨(h p hp).1, ?_⟩, fun p hp => (h p hp).2⟩
      have hkp : 0 < e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have := (h p hp).2
      omega
  have hsdiff : (U \ (U1 ∪ U2)).card + (U1 ∪ U2).card = U.card :=
    Finset.card_sdiff_add_card_eq_card hU12_sub
  have hunion : (U1 ∪ U2).card + (U1 ∩ U2).card = U1.card + U2.card :=
    Finset.card_union_add_card_inter U1 U2
  have hU_card : U.card = ∏ p ∈ P, e p := by simp [U, Finset.card_pi]
  have hU1_card : U1.card = ∏ p ∈ P, (e p - 1) := by simp [U1, Finset.card_pi]
  have hU2_card : U2.card = ∏ p ∈ P, (e p / 2 + 1) := by simp [U2, Finset.card_pi]
  have hUi_card : (U1 ∩ U2).card = ∏ p ∈ P, (e p / 2) := by
    rw [hU12_inter]
    simp [Finset.card_pi]
  dsimp only [P, e] at hU_card hU1_card hU2_card hUi_card
  omega

lemma count_eq_formulaCount {k : ℕ} (hk : 0 < k) {L : List ℕ}
    (hL : L.Perm (k.primeFactors.toList.map k.factorization)) :
    count k = formulaCount L := by
  have hform := count_eq_formula hk
  have hprod : ∀ f : ℕ → ℕ, (L.map f).prod = ∏ p ∈ k.primeFactors, f (k.factorization p) := by
    intro f
    rw [(hL.map f).prod_eq, List.map_map]
    simp [Function.comp_def]
  have h1 : L.prod = ∏ p ∈ k.primeFactors, k.factorization p := by
    simpa [List.map_id] using hprod id
  have h2 := hprod (· / 2)
  have h3 := hprod (· - 1)
  have h4 := hprod (fun e => e / 2 + 1)
  unfold formulaCount
  omega

lemma list_prod_le_prod_of_le :
    ∀ {l1 l2 : List ℕ}, l1.length = l2.length →
      (∀ i (hi1 : i < l1.length) (hi2 : i < l2.length), l1[i] ≤ l2[i]) →
      l1.prod ≤ l2.prod
  | [], [], _, _ => le_rfl
  | a :: l1, b :: l2, hlen, hle => by
    simp only [List.prod_cons]
    refine Nat.mul_le_mul (hle 0 (by simp) (by simp)) ?_
    refine list_prod_le_prod_of_le (by simpa using hlen) (fun i hi1 hi2 => ?_)
    exact hle (i + 1) (by simp; omega) (by simp; omega)

private lemma pow_swap_le {p q a b : ℕ} (hpq : p ≤ q) (hab : a ≤ b) :
    p ^ b * q ^ a ≤ p ^ a * q ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, pow_add]
  have hpd : p ^ d ≤ q ^ d := Nat.pow_le_pow_left hpq d
  calc p ^ a * p ^ d * q ^ a = p ^ d * (p ^ a * q ^ a) := by ring
    _ ≤ q ^ d * (p ^ a * q ^ a) := Nat.mul_le_mul_right _ hpd
    _ = p ^ a * (q ^ a * q ^ d) := by ring

private lemma zipPow_orderedInsert_le :
    ∀ (es ps : List ℕ) (p a : ℕ),
      (p :: ps).Pairwise (· ≤ ·) → ps.length = es.length →
      zipPow (p :: ps) (List.orderedInsert (· ≥ ·) a es) ≤ p ^ a * zipPow ps es
  | [], [], p, a, _, _ => by simp [zipPow, List.orderedInsert]
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | b :: bs, q :: qs, p, a, hpw, hlen => by
    simp only [List.orderedInsert]
    by_cases hab : a ≥ b
    · simp only [hab, ↓reduceIte, zipPow, List.zipWith_cons_cons, List.prod_cons]
      exact le_rfl
    · simp only [hab, ↓reduceIte]
      have hpw_tail : (q :: qs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hpq : p ≤ q := (List.pairwise_cons.mp hpw).1 q (List.mem_cons_self ..)
      have hlen' : qs.length = bs.length := by simpa using hlen
      have ih := zipPow_orderedInsert_le bs qs q a hpw_tail hlen'
      have hle_ab : a ≤ b := Nat.le_of_not_ge hab
      change p ^ b * zipPow (q :: qs) (List.orderedInsert (· ≥ ·) a bs) ≤
        p ^ a * (q ^ b * zipPow qs bs)
      calc p ^ b * zipPow (q :: qs) (List.orderedInsert (· ≥ ·) a bs)
          ≤ p ^ b * (q ^ a * zipPow qs bs) := Nat.mul_le_mul_left _ ih
        _ = (p ^ b * q ^ a) * zipPow qs bs := by ring
        _ ≤ (p ^ a * q ^ b) * zipPow qs bs := Nat.mul_le_mul_right _ (pow_swap_le hpq hle_ab)
        _ = p ^ a * (q ^ b * zipPow qs bs) := by ring

lemma zipPow_insertionSort_le :
    ∀ (es ps : List ℕ), ps.Pairwise (· ≤ ·) → ps.length = es.length →
      zipPow ps (es.insertionSort (· ≥ ·)) ≤ zipPow ps es
  | [], [], _, _ => le_rfl
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen
  | a :: as, p :: ps, hpw, hlen => by
    have hpw' : ps.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hlen' : ps.length = as.length := by simpa using hlen
    have hsort_len : (as.insertionSort (· ≥ ·)).length = as.length :=
      (List.perm_insertionSort (· ≥ ·) as).length_eq
    have ih := zipPow_insertionSort_le as ps hpw' hlen'
    change zipPow (p :: ps) (List.orderedInsert (· ≥ ·) a (as.insertionSort (· ≥ ·))) ≤
      p ^ a * zipPow ps as
    calc zipPow (p :: ps) (List.orderedInsert (· ≥ ·) a (as.insertionSort (· ≥ ·)))
        ≤ p ^ a * zipPow ps (as.insertionSort (· ≥ ·)) :=
          zipPow_orderedInsert_le (as.insertionSort (· ≥ ·)) ps p a hpw (by omega)
      _ ≤ p ^ a * zipPow ps as := Nat.mul_le_mul_left _ ih

lemma zipPow_factorization_props :
    ∀ (ps es : List ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime) →
      (hlen : ps.length = es.length) → (∀ e ∈ es, 1 ≤ e) →
      0 < zipPow ps es ∧
      (zipPow ps es).primeFactors = ps.toFinset ∧
      (∀ i (hi : i < ps.length), (zipPow ps es).factorization ps[i] = es[i]'(by omega))
  | [], [], _, _, _, _ => by simp [zipPow]
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | p :: ps, e :: es, hnodup, hprime, hlen, he1 => by
    have hnd' : ps.Nodup := (List.nodup_cons.mp hnodup).2
    have hp_not_mem : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hp_prime : p.Prime := hprime p (List.mem_cons_self ..)
    have hprime' : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    have hlen' : ps.length = es.length := by simpa using hlen
    have he_pos : 1 ≤ e := he1 e (List.mem_cons_self ..)
    have he1' : ∀ x ∈ es, 1 ≤ x := fun x hx => he1 x (List.mem_cons_of_mem e hx)
    obtain ⟨hm_pos, hm_pf, hm_fac⟩ := zipPow_factorization_props ps es hnd' hprime' hlen' he1'
    have hpe_pos : 0 < p ^ e := pow_pos hp_prime.pos e
    have hval : zipPow (p :: ps) (e :: es) = p ^ e * zipPow ps es := by
      simp [zipPow]
    rw [hval]
    refine ⟨Nat.mul_pos hpe_pos hm_pos, ?_, ?_⟩
    · rw [Nat.primeFactors_mul (Nat.ne_of_gt hpe_pos) (Nat.ne_of_gt hm_pos),
        Nat.primeFactors_pow p (by omega : e ≠ 0), hp_prime.primeFactors, hm_pf]
      simp
    · intro i hi
      rw [Nat.factorization_mul (Nat.ne_of_gt hpe_pos) (Nat.ne_of_gt hm_pos),
        Finsupp.add_apply, hp_prime.factorization_pow, Finsupp.single_apply]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, ↓reduceIte]
        have hm_p0 : (zipPow ps es).factorization p = 0 := by
          by_contra hne
          have : p ∈ (zipPow ps es).primeFactors := Finsupp.mem_support_iff.mpr hne
          rw [hm_pf, List.mem_toFinset] at this
          exact hp_not_mem this
        omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hne : p ≠ ps[j]'(by simpa using hi) := by
          intro heq
          exact hp_not_mem (heq ▸ List.getElem_mem (by simpa using hi))
        rw [if_neg hne, zero_add]
        exact hm_fac j (by simpa using hi)


end A379773.RecordTools
