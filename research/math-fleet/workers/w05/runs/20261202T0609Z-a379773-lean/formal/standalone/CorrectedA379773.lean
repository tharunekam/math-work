import OMAStatements.S_oeis_a379773
import Mathlib

namespace A379773

def scanPrime (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => if a.Prime then a else scanPrime (a + 1) n

def prime : ℕ → ℕ
  | 0 => 2
  | i+1 => scanPrime (prime i+1) (prime i)

theorem scanPrime_spec {a n w : ℕ} (hw : w.Prime) (ha : a ≤ w) (hn : w ≤ a+n) :
    (scanPrime a n).Prime ∧ a ≤ scanPrime a n ∧ scanPrime a n ≤ w := by
  induction n generalizing a with
  | zero => simpa [scanPrime,show a=w by omega] using hw
  | succ n ih =>
    rw [scanPrime]
    split_ifs with h
    · exact ⟨h,le_rfl,ha⟩
    · obtain hne : a ≠ w := fun h' => h (h' ▸ hw)
      obtain ⟨hh,hl,hu⟩ := ih (a:=a+1) (by omega) (by omega)
      exact ⟨hh,by omega,hu⟩

theorem prime_eq_nth (i : ℕ) : prime i = Nat.nth Nat.Prime i := by
  induction i with
  | zero => simp [prime]
  | succ i ih =>
    have hinf := Nat.infinite_setOfPred_prime
    have hp : (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite hinf i
    have hq : (Nat.nth Nat.Prime (i+1)).Prime := Nat.nth_mem_of_infinite hinf (i+1)
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) := Nat.nth_strictMono hinf (Nat.lt_succ_self i)
    obtain ⟨w,hw,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
    have hmin := (Nat.isLeast_nth_of_infinite (n:=i+1) hinf).2
    have hle : Nat.nth Nat.Prime (i+1) ≤ w := hmin ⟨hw,fun j hj =>
      (Nat.nth_monotone hinf (show j ≤ i by omega)).trans_lt h1⟩
    rw [prime,ih]
    have hh := scanPrime_spec hq (by omega : Nat.nth Nat.Prime i+1 ≤ _) (by omega :
      Nat.nth Nat.Prime (i+1) ≤ (Nat.nth Nat.Prime i+1)+Nat.nth Nat.Prime i)
    exact le_antisymm hh.2.2 (hmin ⟨hh.1,fun j hj =>
      (Nat.nth_monotone hinf (show j ≤ i by omega)).trans_lt hh.2.1⟩)

theorem prime_prime (i : ℕ) : (prime i).Prime :=
  prime_eq_nth i ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem prime_strictMono : StrictMono prime := by
  intro i j hij
  simpa only [prime_eq_nth] using Nat.nth_strictMono Nat.infinite_setOfPred_prime hij

def valueFrom (i : ℕ) : List ℕ → ℕ
  | [] => 1
  | e :: es => prime i ^ e * valueFrom (i+1) es

def value := valueFrom 0

def score (es : List ℕ) : ℕ :=
  es.prod + (es.map (· / 2)).prod - (es.map (· - 1)).prod -
    (es.map fun a => a / 2 + 1).prod

def Admissible (es : List ℕ) : Prop :=
  2 ≤ es.length ∧ (∀ e ∈ es, 1 ≤ e) ∧ ∃ e ∈ es, 3 ≤ e

def Shape (es : List ℕ) : Prop :=
  es.Pairwise (· ≥ ·) ∧ (∀ e ∈ es, 2 ≤ e) ∧ ∃ e ∈ es, 3 ≤ e

def Capped (es : List ℕ) : Prop :=
  ∀ (i : Fin es.length) (l : ℕ),
    prime es.length * prime (es.length+1) < prime i.val ^ l → es[i] ≤ 2*l+1

def Dominated (es : List ℕ) : Prop :=
  ∃ v : List ℕ, Admissible v ∧ value v < value (es++[1]) ∧ score (es++[1]) ≤ score v

end A379773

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

/-! Converts a strict record in the original OEIS definition to a record among
lists of exponents on the successive primes. The closed count and the
rearrangement inequality are credited to xor2k, canonical PR 113447. -/
namespace A379773
open OMA.S_oeis_a379773 RecordTools

private def bases (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => prime i :: bases (i+1) n

@[simp] private lemma bases_len (i n : ℕ) : (bases i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [bases, ih]

private lemma bases_get (i n j : ℕ) (h : j < (bases i n).length) :
    (bases i n)[j] = prime (i+j) := by
  induction n generalizing i j with
  | zero => simp at h
  | succ n ih =>
    cases j with
    | zero => simp [bases]
    | succ j =>
      simp only [bases, List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

private lemma bases_prime (i n p : ℕ) (hp : p ∈ bases i n) : p.Prime := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  rw [bases_get, prime_eq_nth]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma bases_nodup (i n : ℕ) : (bases i n).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro x y h
  simp only [bases_get, prime_eq_nth] at h
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  apply Fin.ext
  omega

private lemma value_zip (i : ℕ) (es : List ℕ) :
    valueFrom i es = zipPow (bases i es.length) es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    simp [valueFrom, bases, zipPow, ih, List.length_cons]

private lemma value_props {L : List ℕ} (he1 : ∀ e ∈ L, 1 ≤ e) :
    0 < value L ∧ (value L).primeFactors = (bases 0 L.length).toFinset ∧
      count (value L) = score L ∧
      ∀ i (hi : i < L.length), (value L).factorization (prime i) = L[i] := by
  change 0 < valueFrom 0 L ∧ _
  change 0 < valueFrom 0 L ∧ (valueFrom 0 L).primeFactors = _ ∧
    count (valueFrom 0 L) = _ ∧ ∀ i (hi : i < L.length), (valueFrom 0 L).factorization _ = _
  rw [value_zip]
  let ps := bases 0 L.length
  have hnd := bases_nodup 0 L.length
  obtain ⟨hpos, hpf, hfac⟩ := zipPow_factorization_props ps L hnd
    (bases_prime 0 L.length) (bases_len ..) he1
  refine ⟨hpos, hpf, ?_, ?_⟩
  · apply count_eq_formulaCount hpos
    have hp : (zipPow ps L).primeFactors.toList.Perm ps := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr
      intro x
      rw [Finset.mem_toList, hpf, List.mem_toFinset]
    have hmap : ps.map (zipPow ps L).factorization = L := by
      refine List.ext_getElem (by simp [ps]) (fun i h1 h2 => ?_)
      simp only [List.getElem_map]
      apply hfac
    rw [← hmap] at ⊢
    convert (hp.map (zipPow ps L).factorization).symm using 1
    rw [hmap]
  · intro i hi
    have h := hfac i (by simpa [ps] using hi)
    simpa [ps, bases_get] using h

theorem value_admissible {L : List ℕ} (h : Admissible L) :
    InA378767 (value L) ∧ count (value L) = score L := by
  obtain ⟨hlen,hpos,hcube⟩ := h
  obtain ⟨hv,hpf,hscore,hfac⟩ := value_props hpos
  refine ⟨⟨?_, ?_⟩, hscore⟩
  · intro hpow
    obtain ⟨p,m,hp,hm,hpm⟩ := hpow
    have hsingle : (value L).primeFactors = {p} := by
      rw [← hpm, Nat.primeFactors_pow p (Nat.ne_of_gt hm), (Nat.prime_iff.mpr hp).primeFactors]
    have hcard := congrArg Finset.card hpf
    rw [hsingle, Finset.card_singleton, List.toFinset_card_of_nodup (bases_nodup ..), bases_len] at hcard
    omega
  · obtain ⟨e,he,he3⟩ := hcube
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have hp : (prime i).Prime := by rw [prime_eq_nth]; exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    refine ⟨prime i, hp.one_lt, (hp.pow_dvd_iff_le_factorization hv.ne').mpr ?_⟩
    rwa [hfac i hi]

private lemma prime_le_at {ps : List ℕ} (hpw : ps.Pairwise (· < ·))
    (hpr : ∀ p ∈ ps, p.Prime) (i : ℕ) (hi : i < ps.length) : prime i ≤ ps[i] := by
  rw [prime_eq_nth]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    refine (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime i).2 ⟨hpr _ (List.getElem_mem ..), ?_⟩
    intro j hj
    exact lt_of_le_of_lt (ih j hj (by omega))
      ((List.pairwise_iff_getElem.mp hpw) j i (by omega) hi hj)

private theorem canonical_record {k : ℕ} (hk : 0 < k) (hr : IsRecord k) :
    ∃ L : List ℕ, Admissible L ∧ L.Pairwise (· ≥ ·) ∧ value L = k ∧ count k = score L := by
  have hA := hr.1
  let ps := k.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = k.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hps_nd : ps.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hps_le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hps_lt : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hps_le ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hps_le i j hi hj hij) (fun heq => by
      have hval : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hps_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      omega)
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  let es := ps.map k.factorization
  have : Std.Total (fun a b : ℕ => a ≥ b) := ⟨fun a b => Nat.le_total b a⟩
  have : IsTrans ℕ (fun a b : ℕ => a ≥ b) := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  let L := es.insertionSort (· ≥ ·)
  have hL_perm : L.Perm es := List.perm_insertionSort (· ≥ ·) es
  have hL_pw : L.Pairwise (· ≥ ·) := List.pairwise_insertionSort (· ≥ ·) es
  have hL_len : L.length = k.primeFactors.card := by
    rw [hL_perm.length_eq, List.length_map, hps_len]
  have hL_ge1 : ∀ e ∈ L, 1 ≤ e := by
    intro e he
    have he' : e ∈ es := hL_perm.subset he
    rcases List.mem_map.mp he' with ⟨p, hp, rfl⟩
    have hp_k : p ∈ k.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_k)
  have hL_ge3_ex : ∃ e ∈ L, 3 ≤ e := by
    rcases hA.2 with ⟨m, hm1, hm_dvd⟩
    obtain ⟨p, hp_pr, hp_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp3_dvd : p ^ 3 ∣ k := dvd_trans (pow_dvd_pow_of_dvd hp_m 3) hm_dvd
    have hp_fac : 3 ≤ k.factorization p := by
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp_pr (Nat.ne_of_gt hk)).mp hp3_dvd
      exact this
    have hp_k : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p (by omega)) hp3_dvd, Nat.ne_of_gt hk⟩
    have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp_k
    exact ⟨k.factorization p, hL_perm.symm.subset (List.mem_map_of_mem hp_ps), hp_fac⟩
  have hL_len2 : 2 ≤ L.length := by
    by_contra hlt2
    push Not at hlt2
    have hcard_le1 : k.primeFactors.card ≤ 1 := by omega
    rcases hL_ge3_ex with ⟨e0, he0_mem, _⟩
    have hL_ne : L ≠ [] := List.ne_nil_of_mem he0_mem
    have hcard_pos : 0 < k.primeFactors.card := by
      have := List.length_pos_of_ne_nil hL_ne; omega
    have hcard_eq1 : k.primeFactors.card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hp_mem : p ∈ k.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hk_eq : k = p ^ k.factorization p := by
      have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
      rw [Finsupp.prod] at hfac_prod
      change ∏ q ∈ k.primeFactors, q ^ k.factorization q = k at hfac_prod
      rw [hp_eq, Finset.prod_singleton] at hfac_prod
      exact hfac_prod.symm
    have hfac_pos : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    exact hA.1 ⟨p, k.factorization p, hp_pr.prime, hfac_pos, hk_eq.symm⟩
  have _hL_head3 : 3 ≤ L.head! := by
    rcases L with _ | ⟨a, as⟩
    · simp at hL_len2
    · simp only [List.head!_cons]
      rcases hL_ge3_ex with ⟨e, he, h3e⟩
      rcases List.mem_cons.mp he with rfl | he_as
      · exact h3e
      · have := (List.pairwise_cons.mp hL_pw).1 e he_as
        omega
  have hzip_k : zipPow ps es = k := by
    have hzw : List.zipWith (· ^ ·) ps es = ps.map (fun p => p ^ k.factorization p) := by
      refine List.ext_getElem (by simp [es]) (fun i h1 h2 => ?_)
      simp [es]
    unfold zipPow
    rw [hzw]
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    rw [(hperm_to.map (fun p => p ^ k.factorization p)).prod_eq]
    have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
    rw [Finsupp.prod] at hfac_prod
    simpa using hfac_prod
  have heval_le : value L ≤ k := by
    have h1 : zipPow (bases 0 L.length) L ≤ zipPow ps L := by
      apply list_prod_le_prod_of_le (by simp [hps_len,hL_len])
      intro i hi1 hi2
      simp only [List.getElem_zipWith]
      have hi : i < ps.length := by simp at hi2; omega
      simpa [bases_get] using Nat.pow_le_pow_left (prime_le_at hps_lt hps_pr i hi) _
    have h2 := zipPow_insertionSort_le es ps hps_le (by simp [es])
    change valueFrom 0 L ≤ k
    rw [value_zip]
    exact h1.trans (h2.trans hzip_k.le)
  have hcount_k : count k = formulaCount L := by
    refine count_eq_formulaCount hk ?_
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    exact hL_perm.trans (hperm_to.map k.factorization)
  have had : Admissible L := ⟨hL_len2,hL_ge1,hL_ge3_ex⟩
  have hv := value_admissible had
  have heq : value L = k := by
    apply le_antisymm heval_le
    by_contra! hlt
    have hbad := hr.2 _ hlt hv.1
    change count k = score L at hcount_k
    omega
  exact ⟨L,had,hL_pw,heq,hcount_k⟩

private lemma powerful_of_exponents {L : List ℕ} (he : ∀ e ∈ L, 2 ≤ e)
    {k : ℕ} (hb : 1 < k) (hA : InA378767 k) (hk : value L = k) : InA286708 k := by
  obtain ⟨hv,hpf,_,hfac⟩ := value_props (L:=L) (fun e h => (he e h).trans' (by decide : 1 ≤ 2))
  refine ⟨hb, hA.1, ?_⟩
  intro p hp hpk
  rw [← hk] at hpk ⊢
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpk,hv.ne'⟩
  rw [hpf,List.mem_toFinset] at hmem
  obtain ⟨j,hj,hp'⟩ := List.mem_iff_getElem.mp hmem
  rw [bases_get,Nat.zero_add] at hp'
  have hlen : j < L.length := by simpa using hj
  apply (hp.pow_dvd_iff_le_factorization hv.ne').mpr
  rw [← hp', hfac j hlen]
  exact he _ (List.getElem_mem ..)

private lemma score_singleton {E : List ℕ} (h1 : 1 ∈ E) :
    score (E ++ [1]) = score E := by
  have ha : 0 ∈ E.map (· - 1) := by
    exact List.mem_map.mpr ⟨1,h1,rfl⟩
  have hb : 0 ∈ E.map (· / 2) := by
    exact List.mem_map.mpr ⟨1,h1,rfl⟩
  have hz₁ : (E.map (· - 1)).prod = 0 := List.prod_eq_zero ha
  have hz₂ : (E.map (· / 2)).prod = 0 := List.prod_eq_zero hb
  simp [score,hz₁,hz₂]

private lemma value_append_one (i : ℕ) (E : List ℕ) :
    valueFrom i (E ++ [1]) = valueFrom i E * prime (i+E.length) := by
  induction E generalizing i with
  | nil => simp [valueFrom]
  | cons e es ih =>
    simp only [List.cons_append,valueFrom,ih,List.length_cons]
    rw [show i + 1 + es.length = i + (es.length + 1) by omega, mul_assoc]

theorem source_counterexample (k : ℕ) (hb : 293388480000 < k)
    (hr : IsRecord k) (hn : ¬ InA286708 k) :
    ∃ es : List ℕ, Shape es ∧ value (es ++ [1]) = k ∧ ¬ Dominated es := by
  obtain ⟨L,had,hs,hval,hscore⟩ := canonical_record (by omega : 0 < k) hr
  obtain ⟨hl,hp,hex⟩ := had
  obtain ⟨e,he,he3⟩ := hex
  have hne : L ≠ [] := List.ne_nil_of_mem he
  obtain ⟨E,t,rfl⟩ : ∃ E t, L = E ++ [t] :=
    ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hpair := List.pairwise_append.mp hs
  have ht : t = 1 := by
    have hpos := hp t (by simp)
    by_contra h
    apply hn (powerful_of_exponents (L:=E++[t]) (fun e he => ?_) (by omega) hr.1 hval)
    rcases List.mem_append.mp he with h1 | h1
    · have := hpair.2.2 e h1 t (by simp)
      omega
    · simp only [List.mem_singleton] at h1
      omega
  subst t
  have heE : e ∈ E := by simpa [show e ≠ 1 by omega] using he
  have hE : ∀ x ∈ E, 1 ≤ x := fun x hx => hp x (List.mem_append_left _ hx)
  have hno1 : 1 ∉ E := by
    intro hx
    have hlen : 2 ≤ E.length := by
      rcases E with _ | ⟨a,_ | ⟨b,bs⟩⟩
      · simp at hx
      · simp only [List.mem_singleton] at hx heE
        omega
      · simp
    have hgood := value_admissible (L:=E) ⟨hlen,hE,e,heE,he3⟩
    have hpos := (value_props hE).1
    have hlt : value E < k := by
      rw [← hval]
      change valueFrom 0 E < valueFrom 0 (E ++ [1])
      rw [value_append_one,Nat.zero_add]
      exact (Nat.lt_mul_iff_one_lt_right (show 0 < valueFrom 0 E from hpos)).2 (prime_prime E.length).one_lt
    have hbad := hr.2 _ hlt hgood.1
    rw [hscore, score_singleton hx, hgood.2] at hbad
    omega
  refine ⟨E, ⟨hpair.1, fun x hx => ?_, e,heE,he3⟩, hval, ?_⟩
  · have h1 := hE x hx
    have hne1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
    omega
  · rintro ⟨v,hv,hlt,hsc⟩
    have hgood := value_admissible hv
    rw [hval] at hlt
    have hbad := hr.2 _ hlt hgood.1
    rw [hscore,hgood.2] at hbad
    omega

end A379773

namespace A379773

theorem valueFrom_append (i : ℕ) (xs ys : List ℕ) :
    valueFrom i (xs ++ ys) = valueFrom i xs * valueFrom (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [valueFrom]
  | cons x xs ih => simp only [List.cons_append, valueFrom, ih, List.length_cons, Nat.mul_assoc]
                    rw [show i+1+xs.length=i+(xs.length+1) by omega]

theorem valueFrom_pos (i : ℕ) (xs : List ℕ) : 0 < valueFrom i xs := by
  induction xs generalizing i with
  | nil => exact Nat.zero_lt_one
  | cons e xs ih => exact Nat.mul_pos (Nat.pow_pos (prime_prime i).pos) (ih _)

theorem score_append_one (es : List ℕ) :
    score (es++[1]) = es.prod - (es.map fun a => a/2+1).prod := by
  simp [score]

theorem prod_halfplus_le (es : List ℕ) (h : ∀e ∈ es, 2≤e) :
    (es.map fun a => a/2+1).prod ≤ es.prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := h e (by simp)
    exact Nat.mul_le_mul (by omega : e/2+1 ≤ e) (ih (fun x hx => h x (by simp [hx])))

theorem cap_dominated_split (xs ys : List ℕ) (e l : ℕ)
    (hall : ∀ t ∈ xs ++ e::ys, 2 ≤ t)
    (hp : prime (xs.length+1+ys.length) * prime (xs.length+1+ys.length+1) < prime xs.length ^ l)
    (he : 2*l+2 ≤ e) : Dominated (xs ++ e::ys) := by
  let z := xs ++ (e-l)::ys
  have hl : 0 < l := by
    by_contra! hz
    have : l=0 := by omega
    simp [this] at hp
    have h1 := (prime_prime (xs.length+1+ys.length)).pos
    have h2 := (prime_prime (xs.length+1+ys.length+1)).pos
    omega
  have hz : 3 ≤ e-l := by omega
  refine ⟨(z++[2])++[1], ⟨?_,?_,?_⟩,?_,?_⟩
  · simp [z]; omega
  · intro t ht
    simp only [z,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with (((hh|hh|hh)|rfl)|rfl)
    · exact le_trans (by decide) (hall t (by simp [hh]))
    · omega
    · exact le_trans (by decide) (hall t (by simp [hh]))
    · decide
    · decide
  · exact ⟨e-l,by simp [z],hz⟩
  · let i := xs.length
    let r := xs.length+1+ys.length
    have hmul : prime i^(e-l)*(prime r*prime (r+1)) < prime i^e := by
      have hh := Nat.mul_lt_mul_of_pos_left hp (pow_pos (prime_prime i).pos (e-l))
      rw [←pow_add, Nat.sub_add_cancel (by omega : l ≤ e)] at hh
      exact hh
    have hpos := Nat.mul_pos (Nat.mul_pos (valueFrom_pos 0 xs) (valueFrom_pos (i+1) ys))
      (prime_prime r).pos
    have hh := Nat.mul_lt_mul_of_pos_left hmul hpos
    simp only [value, valueFrom_append,valueFrom,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add,pow_one,Nat.mul_one, z] 
    dsimp [i,r] at hh
    simpa only [pow_two,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh
  · rw [score_append_one,score_append_one]
    let A := xs.prod * ys.prod
    let C := (xs.map fun a => a/2+1).prod * (ys.map fun a => a/2+1).prod
    have hca : C ≤ A := Nat.mul_le_mul (prod_halfplus_le xs (fun t ht => hall t (by simp [ht])))
      (prod_halfplus_le ys (fun t ht => hall t (by simp [ht])))
    have hf : 2*((e-l)/2+1) ≤ e/2+1+(e-2*l) := by omega
    have hd : e+(e-2*l) = 2*(e-l) := by omega
    have hnum : e*A + 2*((e-l)/2+1)*C ≤ 2*(e-l)*A + (e/2+1)*C := by
      have h1 := Nat.mul_le_mul_right C hf
      have h2 := Nat.mul_le_mul_left (e-2*l) hca
      rw [← hd]
      nlinarith
    have hh : e*A - (e/2+1)*C ≤ 2*(e-l)*A - 2*((e-l)/2+1)*C := by omega
    simpa [z,A,C,List.prod_append,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh

theorem capped_of_not_dominated (es : List ℕ) (hs : Shape es) (hn : ¬Dominated es) : Capped es := by
  intro i l h
  by_contra! hf
  let xs := es.take i.val
  let ys := es.drop (i.val+1)
  have hxs : xs.length = i.val := by simp [xs]
  have hsplit : xs ++ es[i]::ys = es := by
    dsimp [xs,ys]
    rw [List.getElem_cons_drop i.isLt,List.take_append_drop]
  have hlen : xs.length+1+ys.length = es.length := by
    have := congrArg List.length hsplit
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using this
  apply hn
  have hd := cap_dominated_split xs ys es[i] l (by rw [hsplit]; exact hs.2.1)
    (by rw [hlen,hxs]; exact h) (by omega)
  simpa only [hsplit] using hd

theorem dominated_last_increment (xs : List ℕ) (h : ℕ) (hshape : Shape (xs++[h]))
    (hlen : 1 ≤ xs.length)
    (hd : h*(xs.map (·-1)).prod + (h%2)*(xs.map fun a=>a/2+1).prod ≤ xs.prod) :
    Dominated (xs++[h]) := by
  have hh : 2 ≤ h := hshape.2.1 h (by simp)
  refine ⟨xs++[h+1],⟨by simpa using hlen,?_,h+1,by simp,by omega⟩,?_,?_⟩
  · intro t ht
    simp only [List.mem_append,List.mem_singleton] at ht
    rcases ht with ht|rfl
    · exact le_trans (by decide) (hshape.2.1 t (by simp [ht]))
    · omega
  · simp only [value,valueFrom_append,valueFrom,List.length_append,List.length_singleton,
      Nat.zero_add,pow_one,Nat.mul_one]
    rw [pow_succ,Nat.mul_assoc]
    gcongr
    · exact valueFrom_pos ..
    · exact (pow_pos (prime_prime _).pos _)
    · exact prime_strictMono (Nat.lt_succ_self _)
  · rw [score_append_one]
    simp only [score,List.prod_append,List.map_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.add_sub_cancel]
    have hca := Nat.mul_le_mul (prod_halfplus_le xs (fun t ht => hshape.2.1 t (by simp [ht])))
      (by omega : h/2+1≤h)
    have he : (h+1)/2 = h/2 + h%2 := by omega
    rw [he]
    have h0 := Nat.mul_le_mul_left (h/2+h%2) (Nat.zero_le (xs.map (·/2)).prod)
    have h1 : xs.prod*h + (xs.map (·-1)).prod*h +
        (xs.map fun a=>a/2+1).prod*(h/2+h%2+1) ≤
      xs.prod*(h+1) + (xs.map (·/2)).prod*(h/2+h%2) + (xs.map fun a=>a/2+1).prod*(h/2+1) := by
      nlinarith
    omega

end A379773

namespace A379773

def ratio (f : ℕ → ℕ) (e : ℕ) : ℚ := (f e : ℚ) / e

def decay := ratio (·-1)
def halfRatio := ratio (fun e => e/2+1)

private theorem normalized_prod (f : ℕ → ℕ) (es : List ℕ) (hp : ∀e∈es,0<e) :
    ((es.map f).prod : ℚ) = (es.map (ratio f)).prod * es.prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hh := hp e (by simp)
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul]
    rw [ih (fun t ht => hp t (by simp [ht]))]
    dsimp [ratio]
    field_simp

private theorem nonneg_ratio_prod (f : ℕ → ℕ) (es : List ℕ) : 0 ≤ (es.map (ratio f)).prod := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  unfold ratio
  positivity

private theorem decay_le_decay {a b : ℕ} (hab : a ≤ b) : decay a ≤ decay b := by
  by_cases ha : a=0
  · subst a
    simp [decay,ratio]
    positivity
  have hb : 0 < b := by omega
  have ha' : 0 < a := by omega
  simp only [decay,ratio]
  rw [div_le_div_iff₀ (by exact_mod_cast ha') (by exact_mod_cast hb)]
  rw [Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b)]
  push_cast
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  linarith

private theorem decay_le_one (e : ℕ) : decay e ≤ 1 := by
  by_cases he : e=0
  · simp [he,decay,ratio]
  rw [decay,ratio,div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero he)]
  simp

private theorem halfRatio_le_one (e : ℕ) (he : 2≤e) : halfRatio e ≤ 1 := by
  rw [halfRatio,ratio,div_le_iff₀ (by exact_mod_cast (show 0<e by omega))]
  simp only [one_mul]
  exact_mod_cast (show e/2+1 ≤ e by omega)

private theorem halfRatio_le (e : ℕ) (he : 3≤e) : halfRatio e ≤ 3/4 := by
  rw [halfRatio,ratio,div_le_div_iff₀ (by exact_mod_cast (show 0<e by omega)) (by norm_num)]
  exact_mod_cast (show (e/2+1)*4 ≤ 3*e by omega)

private theorem prod_decay_mono {xs ys : List ℕ} (h : List.Forall₂ (·≤·) xs ys) :
    (xs.map decay).prod ≤ (ys.map decay).prod := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.map_cons,List.prod_cons]
    apply mul_le_mul (decay_le_decay hab) ih (nonneg_ratio_prod _ _) (by unfold decay ratio; positivity)

private theorem map_pow_bound (f : ℕ → ℚ) (b : ℚ) (xs : List ℕ)
    (hn : ∀e∈xs,0≤f e) (hm : ∀e∈xs,f e≤b) : (xs.map f).prod ≤ b^xs.length := by
  have hh := List.prod_map_le_prod_map₀ f (fun _ => b) hn hm
  simpa [List.map_const,List.prod_replicate] using hh

theorem ratio_dominance (pre tail caps : List ℕ) (e u : ℕ)
    (hs : Shape ((pre++tail)++[e])) (hc : List.Forall₂ (·≤·) tail caps) (he : e≤u)
    (hfixed : (u:ℚ) * (caps.map decay).prod + (3/4 : ℚ)^tail.length ≤ 1) :
    e*((pre++tail).map (·-1)).prod + (e%2)*((pre++tail).map fun a=>a/2+1).prod ≤ (pre++tail).prod := by
  let xs := pre++tail
  have hxs : ∀t∈xs,2≤t := fun t ht => hs.2.1 t (List.mem_append_left _ ht)
  have hpos : ∀t∈xs,0<t := fun t ht => (by omega : 0<2).trans_le (hxs t ht)
  have he2 : 2≤e := hs.2.1 e (by simp)
  have hpre : (pre.map decay).prod ≤ 1 := by
    apply le_trans (map_pow_bound decay 1 pre
      (fun _ _ => by unfold decay ratio; positivity) (fun e _ => decay_le_one e))
    simp
  have hB : (xs.map decay).prod ≤ (caps.map decay).prod := by
    dsimp [xs]
    rw [List.map_append,List.prod_append]
    exact (mul_le_of_le_one_left (nonneg_ratio_prod _ _) hpre).trans (prod_decay_mono hc)
  have hC : (e%2:ℕ) * (xs.map halfRatio).prod ≤ (3/4:ℚ)^tail.length := by
    by_cases heven : e%2=0
    · rw [heven]
      simp only [Nat.cast_zero,zero_mul]
      positivity
    have hodd : e%2=1 := by omega
    have he3 : 3 ≤ e := by omega
    have hlarge : ∀t∈tail,3≤t := fun t ht => he3.trans
      ((List.pairwise_append.mp hs.1).2.2 t (List.mem_append_right _ ht) e (by simp))
    have hpreC : (pre.map halfRatio).prod ≤ 1 := by
      apply le_trans (map_pow_bound halfRatio 1 pre
        (fun _ _ => by unfold halfRatio ratio; positivity)
        (fun t ht => halfRatio_le_one _ (hxs t (List.mem_append_left _ ht))))
      simp
    rw [hodd]
    simp only [Nat.cast_one,one_mul,xs,List.map_append,List.prod_append]
    exact (mul_le_of_le_one_left (nonneg_ratio_prod _ _) hpreC).trans
      (map_pow_bound halfRatio (3/4) tail (fun _ _ => by unfold halfRatio ratio; positivity)
        (fun t ht => halfRatio_le _ (hlarge t ht)))
  have hd := mul_le_mul (show (e:ℚ)≤u by exact_mod_cast he) hB (nonneg_ratio_prod _ xs) (by positivity)
  have hsum := (add_le_add hd hC).trans hfixed
  have hmul := mul_le_mul_of_nonneg_right hsum (show 0≤(xs.prod:ℚ) by positivity)
  have hA := normalized_prod (·-1) xs hpos
  have hD := normalized_prod (fun a=>a/2+1) xs hpos
  change (↑((xs.map (fun a : ℕ => (a-1:ℕ))).prod):ℚ) = (xs.map decay).prod * xs.prod at hA
  change (↑((xs.map fun a : ℕ => (a/2+1:ℕ)).prod):ℚ) = (xs.map halfRatio).prod * xs.prod at hD
  change e*(xs.map (·-1)).prod + (e%2)*(xs.map fun a=>a/2+1).prod ≤ xs.prod
  exact_mod_cast (show (e:ℚ)*(↑((xs.map (fun a : ℕ => (a-1:ℕ))).prod):ℚ) + (e%2:ℕ)*(↑((xs.map fun a : ℕ => (a/2+1:ℕ)).prod):ℚ) ≤ (xs.prod:ℚ) by
    rw [hA,hD]
    linarith)
end A379773

namespace A379773

def shortPower (j : ℕ) : ℕ :=
  if j=0 then 8 else if j=1 then 6 else if j=2 then 5 else if j≤4 then 4 else 3

def shortPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139]

theorem short_prime_table (i : ℕ) (hi : i < 34) :
    prime i = shortPrimes[i]! := by
  have hnext : ∀ k : Fin 33, scanPrime (shortPrimes[k.val]!+1) shortPrimes[k.val]! =
      shortPrimes[k.val+1]! := by decide +kernel
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prime,ih (by omega)]
    exact hnext ⟨i,by omega⟩

theorem small_prime_gap (r j : ℕ) (hl : 17≤r) (hu : r≤32) (hj : j<16) :
    prime r * prime (r+1) < prime (r-16+j)^shortPower j := by
  have hp : ∀ (k t : Fin 16), shortPrimes[k.val+17]! * shortPrimes[k.val+18]! <
      shortPrimes[k.val+1+t.val]! ^ shortPower t.val := by decide +kernel
  rw [short_prime_table _ (by omega),short_prime_table _ (by omega),short_prime_table _ (by omega)]
  have hh := hp ⟨r-17,by omega⟩ ⟨j,hj⟩
  dsimp only at hh
  simpa only [show r-17+17=r by omega,show r-17+18=r+1 by omega,
    show r-17+1+j=r-16+j by omega] using hh

end A379773

namespace A379773

def windowCaps (l : ℕ) (w : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin l => 2*w i.val + 1)

theorem dominated_of_window (xs : List ℕ) (e l : ℕ) (w : ℕ → ℕ)
    (hs : Shape (xs++[e])) (hc : Capped (xs++[e])) (hx : 1≤xs.length) (hl : l≤xs.length)
    (hp : ∀j≤l, prime (xs.length+1) * prime (xs.length+2) < prime (xs.length-l+j) ^ w j)
    (hw : w l ≤ 3)
    (hn : 7*((windowCaps l w).map decay).prod + (3/4:ℚ)^l ≤ 1) :
    Dominated (xs++[e]) := by
  let s := xs.length-l
  let pre := xs.take s
  let tail := xs.drop s
  have hdecomp : pre++tail=xs := List.take_append_drop ..
  have hlen : tail.length=l := by simp [tail,s]; omega
  have hlen' : (xs++[e]).length=xs.length+1 := by simp
  have hcap (j : ℕ) (hj : j≤l) :
      (xs++[e])[s+j]'(by rw [hlen']; dsimp [s]; omega) ≤ 2*w j+1 := by
    apply hc ⟨s+j,(by rw [hlen']; dsimp [s]; omega)⟩ (w j)
    simpa only [hlen'] using hp j hj
  have ht : List.Forall₂ (·≤·) tail (windowCaps l w) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [windowCaps,hlen],?_⟩
    intro j hj hjs
    have hj' : j<l := hlen ▸ hj
    have hsmall : s+j<xs.length := by dsimp [s]; omega
    have hh := hcap j (Nat.le_of_lt hj')
    rw [List.getElem_append_left hsmall] at hh
    simpa [windowCaps,tail,List.getElem_drop] using hh
  have he7 : e≤7 := by
    have hlast := hcap l le_rfl
    have hsl : s+l=xs.length := Nat.sub_add_cancel hl
    simp only [hsl,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at hlast
    omega
  have hh := ratio_dominance pre tail (windowCaps l w) e 7
    (by simpa only [hdecomp] using hs) ht he7 (by norm_cast; simpa only [hlen] using hn)
  apply dominated_last_increment xs e hs hx
  simpa only [hdecomp] using hh

theorem middle_dominated (xs : List ℕ) (e : ℕ) (hs : Shape (xs++[e])) (hc : Capped (xs++[e]))
    (h17 : 17≤xs.length+1) (h32 : xs.length+1≤32) : Dominated (xs++[e]) := by
  apply dominated_of_window xs e 15 shortPower hs hc (by omega) (by omega)
  · intro j hj
    have hh := small_prime_gap (xs.length+1) j h17 h32 (by omega)
    simpa only [show xs.length+1-16=xs.length-15 by omega] using hh
  · decide
  · decide +kernel

theorem far_dominated (xs : List ℕ) (e : ℕ) (hs : Shape (xs++[e])) (hc : Capped (xs++[e]))
    (h33 : 33≤xs.length+1)
    (hgap : prime ((xs.length-14)+15) * prime ((xs.length-14)+16) < prime (xs.length-14)^3) :
    Dominated (xs++[e]) := by
  apply dominated_of_window xs e 14 (fun _=>3) hs hc (by omega) (by omega)
  · intro j hj
    have hmono := Nat.pow_le_pow_left (prime_strictMono.monotone (Nat.le_add_right (xs.length-14) j)) 3
    apply lt_of_lt_of_le _ hmono
    simpa only [show xs.length-14+15=xs.length+1 by omega,show xs.length-14+16=xs.length+2 by omega]
      using hgap
  · decide
  · decide +kernel

end A379773

namespace A379773.PrimeCertificate

/-- Checks a dyadic block of candidate divisors. The balanced recursion lets the
kernel verify large prime certificates without a long linear reduction stack. -/
def clear (p a : ℕ) : ℕ → Bool
  | 0 => !((p % a) == 0)
  | k+1 => clear p a k && clear p (a+2^k) k

theorem clear_spec {p a k q : ℕ} (h : clear p a k = true) (ha : a ≤ q)
    (hb : q < a+2^k) : ¬ q ∣ p := by
  induction k generalizing a with
  | zero =>
    have hq : q = a := by simp at hb; omega
    subst q
    simpa [clear,Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    simp only [clear,Bool.and_eq_true] at h
    rw [pow_succ] at hb
    by_cases hle : q<a+2^k
    · exact ih h.1 ha hle
    · exact ih h.2 (by omega) (by omega)

theorem certify (p k : ℕ) (hp : 2 ≤ p) (hlim : p < (2+2^k)^2)
    (hc : clear p 2 k = true) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp,fun q hq hl => clear_spec hc hq (hl.trans_lt ?_)⟩
  apply Nat.sqrt_lt.mpr
  simpa only [sq] using hlim

end A379773.PrimeCertificate

/-! Explicit short intervals containing sixteen primes, followed by Bertrand's bound. -/
namespace A379773

private theorem next_prime_le {w : ℕ} (i : ℕ) (hw : w.Prime) (hlt : prime i < w) :
    prime (i+1) ≤ w := by
  rw [prime_eq_nth]
  apply (Nat.isLeast_nth_of_infinite (n:=i+1) Nat.infinite_setOfPred_prime).2
  refine ⟨hw, fun j hj => ?_⟩
  rw [←prime_eq_nth]
  exact (prime_strictMono.monotone (show j ≤ i by omega)).trans_lt hlt

private theorem bertrand_iter (i n : ℕ) : prime (i+n) ≤ 2^n * prime i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨w,hw,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul _ (prime_prime (i+n)).ne_zero
    calc prime (i+n+1) ≤ w := next_prime_le _ hw hl
      _ ≤ 2 * prime (i+n) := hu
      _ ≤ 2 * (2^n * prime i) := Nat.mul_le_mul_left _ ih
      _ = 2^(n+1)*prime i := by ring

private def primeChain (b : ℕ) : List ℕ → Prop
  | [] => True
  | p::ps => b < p ∧ p.Prime ∧ primeChain p ps

private lemma prime_chain_bound (ps : List ℕ) (i b : ℕ) (hib : prime i ≤ b)
    (hc : primeChain b ps) : prime (i+ps.length) ≤ ps.foldl (fun _ p => p) b := by
  induction ps generalizing i b with
  | nil => simpa using hib
  | cons p ps ih =>
    have hn : prime (i+1) ≤ p := next_prime_le _ hc.2.1 (hib.trans_lt hc.1)
    have h := ih (i+1) p hn hc.2.2
    simpa only [List.length_cons, List.foldl_cons, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using h

private lemma short_interval (i b low : ℕ) (ps : List ℕ) (hlen : ps.length = 16)
    (hc : primeChain b ps) (hlo : low ≤ prime i) (hhi : prime i ≤ b)
    (hn : (ps.foldl (fun _ p => p) b)^2 < low^3) :
    prime (i+15)*prime (i+16) < prime i^3 := by
  have h16 := prime_chain_bound ps i b hhi hc
  rw [hlen] at h16
  have h15 := (prime_strictMono.monotone (by omega : i+15 ≤ i+16)).trans h16
  exact (Nat.mul_le_mul h15 h16).trans_lt (by
    rw [←sq]
    exact hn.trans_le (Nat.pow_le_pow_left hlo 3))

private theorem p257 : Nat.Prime 257 := by decide +kernel
private theorem p263 : Nat.Prime 263 := by decide +kernel
private theorem p269 : Nat.Prime 269 := by decide +kernel
private theorem p271 : Nat.Prime 271 := by decide +kernel
private theorem p277 : Nat.Prime 277 := by decide +kernel
private theorem p281 : Nat.Prime 281 := by decide +kernel
private theorem p283 : Nat.Prime 283 := by decide +kernel
private theorem p293 : Nat.Prime 293 := by decide +kernel
private theorem p307 : Nat.Prime 307 := by decide +kernel
private theorem p311 : Nat.Prime 311 := by decide +kernel
private theorem p313 : Nat.Prime 313 := by decide +kernel
private theorem p317 : Nat.Prime 317 := by decide +kernel
private theorem p331 : Nat.Prime 331 := by decide +kernel
private theorem p337 : Nat.Prime 337 := by decide +kernel
private theorem p347 : Nat.Prime 347 := by decide +kernel
private theorem p349 : Nat.Prime 349 := by decide +kernel

private theorem block0 : primeChain 256 [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349] :=
  ⟨by decide, p257, by decide, p263, by decide, p269, by decide, p271, by decide, p277, by decide, p281, by decide, p283, by decide, p293, by decide, p307, by decide, p311, by decide, p313, by decide, p317, by decide, p331, by decide, p337, by decide, p347, by decide, p349, trivial⟩

private theorem p2053 : Nat.Prime 2053 := by decide +kernel
private theorem p2063 : Nat.Prime 2063 := by decide +kernel
private theorem p2069 : Nat.Prime 2069 := by decide +kernel
private theorem p2081 : Nat.Prime 2081 := by decide +kernel
private theorem p2083 : Nat.Prime 2083 := by decide +kernel
private theorem p2087 : Nat.Prime 2087 := by decide +kernel
private theorem p2089 : Nat.Prime 2089 := by decide +kernel
private theorem p2099 : Nat.Prime 2099 := by decide +kernel
private theorem p2111 : Nat.Prime 2111 := by decide +kernel
private theorem p2113 : Nat.Prime 2113 := by decide +kernel
private theorem p2129 : Nat.Prime 2129 := by decide +kernel
private theorem p2131 : Nat.Prime 2131 := by decide +kernel
private theorem p2137 : Nat.Prime 2137 := by decide +kernel
private theorem p2141 : Nat.Prime 2141 := by decide +kernel
private theorem p2143 : Nat.Prime 2143 := by decide +kernel
private theorem p2153 : Nat.Prime 2153 := by decide +kernel

private theorem block1 : primeChain 2048 [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153] :=
  ⟨by decide, p2053, by decide, p2063, by decide, p2069, by decide, p2081, by decide, p2083, by decide, p2087, by decide, p2089, by decide, p2099, by decide, p2111, by decide, p2113, by decide, p2129, by decide, p2131, by decide, p2137, by decide, p2141, by decide, p2143, by decide, p2153, trivial⟩

private theorem p65537 : Nat.Prime 65537 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65539 : Nat.Prime 65539 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65543 : Nat.Prime 65543 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65551 : Nat.Prime 65551 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65557 : Nat.Prime 65557 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65563 : Nat.Prime 65563 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65579 : Nat.Prime 65579 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65581 : Nat.Prime 65581 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65587 : Nat.Prime 65587 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65599 : Nat.Prime 65599 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65609 : Nat.Prime 65609 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65617 : Nat.Prime 65617 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65629 : Nat.Prime 65629 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65633 : Nat.Prime 65633 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65647 : Nat.Prime 65647 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65651 : Nat.Prime 65651 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)

private theorem block2 : primeChain 65536 [65537, 65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651] :=
  ⟨by decide, p65537, by decide, p65539, by decide, p65543, by decide, p65551, by decide, p65557, by decide, p65563, by decide, p65579, by decide, p65581, by decide, p65587, by decide, p65599, by decide, p65609, by decide, p65617, by decide, p65629, by decide, p65633, by decide, p65647, by decide, p65651, trivial⟩

private theorem p8388617 : Nat.Prime 8388617 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388619 : Nat.Prime 8388619 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388623 : Nat.Prime 8388623 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388637 : Nat.Prime 8388637 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388673 : Nat.Prime 8388673 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388683 : Nat.Prime 8388683 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388691 : Nat.Prime 8388691 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388697 : Nat.Prime 8388697 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388733 : Nat.Prime 8388733 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388739 : Nat.Prime 8388739 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388761 : Nat.Prime 8388761 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388763 : Nat.Prime 8388763 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388791 : Nat.Prime 8388791 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388811 : Nat.Prime 8388811 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388833 : Nat.Prime 8388833 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388841 : Nat.Prime 8388841 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)

private theorem block3 : primeChain 8388608 [8388617, 8388619, 8388623, 8388637, 8388673, 8388683, 8388691, 8388697, 8388733, 8388739, 8388761, 8388763, 8388791, 8388811, 8388833, 8388841] :=
  ⟨by decide, p8388617, by decide, p8388619, by decide, p8388623, by decide, p8388637, by decide, p8388673, by decide, p8388683, by decide, p8388691, by decide, p8388697, by decide, p8388733, by decide, p8388739, by decide, p8388761, by decide, p8388763, by decide, p8388791, by decide, p8388811, by decide, p8388833, by decide, p8388841, trivial⟩

private theorem p2147483659 : Nat.Prime 2147483659 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483693 : Nat.Prime 2147483693 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483713 : Nat.Prime 2147483713 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483743 : Nat.Prime 2147483743 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483777 : Nat.Prime 2147483777 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483783 : Nat.Prime 2147483783 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483813 : Nat.Prime 2147483813 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483857 : Nat.Prime 2147483857 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483867 : Nat.Prime 2147483867 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483869 : Nat.Prime 2147483869 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483887 : Nat.Prime 2147483887 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483893 : Nat.Prime 2147483893 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483929 : Nat.Prime 2147483929 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483951 : Nat.Prime 2147483951 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483993 : Nat.Prime 2147483993 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483999 : Nat.Prime 2147483999 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)

private theorem block4 : primeChain 2147483648 [2147483659, 2147483693, 2147483713, 2147483743, 2147483777, 2147483783, 2147483813, 2147483857, 2147483867, 2147483869, 2147483887, 2147483893, 2147483929, 2147483951, 2147483993, 2147483999] :=
  ⟨by decide, p2147483659, by decide, p2147483693, by decide, p2147483713, by decide, p2147483743, by decide, p2147483777, by decide, p2147483783, by decide, p2147483813, by decide, p2147483857, by decide, p2147483867, by decide, p2147483869, by decide, p2147483887, by decide, p2147483893, by decide, p2147483929, by decide, p2147483951, by decide, p2147483993, by decide, p2147483999, trivial⟩

theorem prime_cube_gap (i : ℕ) (hi : 18 ≤ i) :
    prime (i+15) * prime (i+16) < prime i ^ 3 := by
  have hl : 64 ≤ prime i := (show 64 ≤ prime 18 by decide +kernel).trans
    (prime_strictMono.monotone hi)
  by_cases h0 : prime i ≤ 256
  · exact short_interval i 256 64 _ rfl block0 (by omega) h0 (by decide +kernel)
  by_cases h1 : prime i ≤ 2048
  · exact short_interval i 2048 256 _ rfl block1 (by omega) h1 (by decide +kernel)
  by_cases h2 : prime i ≤ 65536
  · exact short_interval i 65536 2048 _ rfl block2 (by omega) h2 (by decide +kernel)
  by_cases h3 : prime i ≤ 8388608
  · exact short_interval i 8388608 65536 _ rfl block3 (by omega) h3 (by decide +kernel)
  by_cases h4 : prime i ≤ 2147483648
  · exact short_interval i 2147483648 8388608 _ rfl block4 (by omega) h4 (by decide +kernel)
  have hh := Nat.mul_le_mul (bertrand_iter i 15) (bertrand_iter i 16)
  have hs := Nat.mul_lt_mul_of_pos_right (show 2147483648 < prime i by omega)
    (pow_pos (prime_prime i).pos 2)
  calc prime (i+15)*prime (i+16)
      ≤ 2^15*prime i*(2^16*prime i) := hh
    _ = 2147483648*(prime i)^2 := by ring
    _ < (prime i)*(prime i)^2 := hs
    _ = (prime i)^3 := by ring

end A379773

namespace A379773

theorem large_dominated (es : List ℕ) (hs : Shape es) (hc : Capped es) (hr : 17≤es.length) :
    Dominated es := by
  have hne : es ≠ [] := by intro h; simp [h] at hr
  obtain ⟨xs,e,rfl⟩ : ∃ xs e, xs++[e]=es :=
    ⟨es.dropLast,es.getLast hne,List.dropLast_concat_getLast hne⟩
  simp only [List.length_append,List.length_singleton] at hr
  by_cases h32 : xs.length+1≤32
  · exact middle_dominated xs e hs hc hr h32
  · exact far_dominated xs e hs hc (by omega) (prime_cube_gap (xs.length-14) (by omega))

end A379773

namespace A379773.FiniteBox

abbrev LE : List ℕ → List ℕ → Prop := List.Forall₂ (· ≤ ·)

theorem le_append {a b c d : List ℕ} (hab : LE a b) (hcd : LE c d) :
    LE (a ++ c) (b ++ d) := by
  induction hab with
  | nil => exact hcd
  | cons h _ ih => exact .cons h ih

theorem le_refl (a : List ℕ) : LE a a := by
  induction a with
  | nil => exact .nil
  | cons _ _ ih => exact .cons le_rfl ih

theorem le_valueFrom {a b : List ℕ} (hab : LE a b) (i : ℕ) :
    valueFrom i a ≤ valueFrom i b := by
  induction hab generalizing i with
  | nil => simp [valueFrom]
  | cons he _ ih =>
    apply Nat.mul_le_mul _ (ih (i+1))
    exact Nat.pow_le_pow_right (by rw [prime_eq_nth]; exact
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos) he

def H (a : List ℕ) := (a.map (fun x => x/2+1)).prod
def G (a : List ℕ) := a.prod - H a

theorem H_le_prod {a : List ℕ} (ha : ∀ x ∈ a, 2 ≤ x) : H a ≤ a.prod := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    have h := ha x (by simp)
    exact Nat.mul_le_mul (by omega : x/2+1 ≤ x) (ih (fun y hy => ha y (by simp [hy])))

theorem le_H {a b : List ℕ} (hab : LE a b) : H a ≤ H b := by
  induction hab with
  | nil => rfl
  | @cons x y _ _ he _ ih => exact Nat.mul_le_mul (by omega : x/2+1 ≤ y/2+1) ih

theorem G_cons {x : ℕ} {t : List ℕ} (hx : 2 ≤ x) (ht : ∀ z ∈ t, 2 ≤ z) :
    G (x::t) = x * G t + (x - (x/2+1)) * H t := by
  have hp := H_le_prod ht
  have hs : x/2+1 ≤ x := by omega
  simp only [G, H, List.prod_cons, List.map_cons] at *
  rw [Nat.mul_sub, Nat.sub_mul]
  have h1 := Nat.mul_le_mul_left x hp
  have h2 := Nat.mul_le_mul_right ((t.map fun x => x / 2 + 1).prod) hs
  omega

theorem le_G {a b : List ℕ} (hab : LE a b) (ha : ∀ x ∈ a, 2 ≤ x) :
    G a ≤ G b := by
  have hb : ∀ x ∈ b, 2 ≤ x := by
    induction hab with
    | nil => simp
    | @cons x y a b h _ ih =>
      exact List.forall_mem_cons.mpr ⟨le_trans (ha x (by simp)) h,
        ih (fun z hz => ha z (by simp [hz]))⟩
  induction hab with
  | nil => rfl
  | @cons x y a b h ht ih =>
    obtain ⟨hx,ha⟩ := List.forall_mem_cons.mp ha
    obtain ⟨hy,hb⟩ := List.forall_mem_cons.mp hb
    rw [G_cons hx ha,G_cons hy hb]
    exact Nat.add_le_add (Nat.mul_le_mul h (ih ha hb))
      (Nat.mul_le_mul (by omega) (le_H ht))

theorem le_reverse {a b : List ℕ} (hab : LE a b) : LE a.reverse b.reverse := by
  induction hab with
  | nil => exact .nil
  | cons h _ ih => simpa only [List.reverse_cons] using le_append ih (.cons h .nil)

theorem le_replicate (l : List ℕ) (m : ℕ) (h : ∀ x ∈ l, m ≤ x) :
    LE (List.replicate l.length m) l := by
  induction l with
  | nil => exact .nil
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,List.replicate_succ]
    exact .cons hx (ih ht)

theorem G_eq_score (a : List ℕ) : G a = score (a++[1]) := by
  simp [G,H,score,List.map_append,List.prod_append]

def cover (oracle : ℕ → ℕ → Bool) (caps : List ℕ) (suffix : List ℕ) (least : ℕ) : Bool :=
  let upper := caps.reverse ++ suffix
  let lower := List.replicate caps.length least ++ suffix
  if value (upper++[1]) ≤ 293388480000 then true
  else if oracle (value (lower++[1])) (G upper) then true
  else
    match caps with
    | [] => false
    | u::us => (List.range (u+1-least)).all fun k =>
        cover oracle us ((least+k)::suffix) (least+k)

theorem cover_sound {oracle : ℕ → ℕ → Bool}
    (horacle : ∀ x y, oracle x y = true →
      ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w)
    {caps rem suffix : List ℕ} {least : ℕ}
    (hc : LE rem caps) (hsort : rem.Pairwise (· ≤ ·))
    (hlo : ∀ e ∈ rem, least ≤ e)
    (h2 : ∀ e ∈ rem.reverse++suffix, 2 ≤ e)
    (hb : 293388480000 < value ((rem.reverse++suffix)++[1]))
    (hcheck : cover oracle caps suffix least = true) :
    Dominated (rem.reverse++suffix) := by
  induction hc generalizing suffix least with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at *
    change (if value (suffix++[1]) ≤ 293388480000 then true
      else if oracle (value (suffix++[1])) (G suffix) then true else false) = true at hcheck
    have hh : oracle (value (suffix++[1])) (G suffix) = true := by
      simpa [Nat.not_le.mpr hb] using hcheck
    obtain ⟨w,hw,hv,hs⟩ := horacle _ _ hh
    exact ⟨w,hw,hv,G_eq_score suffix ▸ hs⟩
  | @cons x u xs us hx hc ih =>
    have hhigh := le_append (le_reverse (List.Forall₂.cons hx hc)) (le_refl suffix)
    have hlow : LE (List.replicate (u::us).length least ++ suffix)
        ((x::xs).reverse++suffix) := by
      apply le_append _ (le_refl suffix)
      have hh := le_replicate (x::xs).reverse least (fun y hy => hlo y (List.mem_reverse.mp hy))
      simpa [hc.length_eq] using hh
    unfold cover at hcheck
    dsimp only at hcheck
    split_ifs at hcheck with hbound htest
    · have hle := le_valueFrom (le_append hhigh (le_refl [1])) 0
      unfold value at *
      omega
    · obtain ⟨w,hw,hv,hs⟩ := horacle _ _ htest
      refine ⟨w,hw,lt_of_lt_of_le hv (le_valueFrom (le_append hlow (le_refl [1])) 0),?_⟩
      rw [← G_eq_score]
      exact (le_G hhigh h2).trans hs
    · obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hsort
      have hlx := hlo x (by simp)
      have hv : x-least ∈ List.range (u+1-least) := List.mem_range.mpr (by omega)
      have hk := List.all_eq_true.mp hcheck (x-least) hv
      have heq : least+(x-least) = x := by omega
      rw [heq] at hk
      have hev : (x::xs).reverse++suffix = xs.reverse++(x::suffix) := by simp
      rw [hev] at h2 hb ⊢
      exact ih htail hfirst h2 hb hk

end A379773.FiniteBox

namespace A379773.FiniteBox

def shrink (a : List ℕ) := (a.map (·-1)).prod

def ratioPass (xs : List ℕ) (h : ℕ) : Bool :=
  decide (0 < xs.length ∧
    h * shrink xs * 4^xs.length + 3^xs.length * xs.prod ≤ xs.prod * 4^xs.length)

theorem prod_decay (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x) :
    (xs.map decay).prod = (shrink xs : ℚ) / xs.prod := by
  induction xs with
  | nil => simp [shrink]
  | cons x t ih =>
    have hh := hp x (by simp)
    have ht : ∀ y ∈ t, 0 < y := fun y hy => hp y (by simp [hy])
    simp only [List.map_cons,List.prod_cons]
    rw [ih ht]
    simp [shrink,decay,ratio,div_mul_div_comm]

theorem ratioPass_sound {es upper : List ℕ} (h : ℕ) (hShape : Shape (es++[h]))
    (hcap : LE es upper) (hpass : ratioPass upper h = true) : Dominated (es++[h]) := by
  obtain ⟨hne,hm⟩ : 0 < upper.length ∧ _ := of_decide_eq_true hpass
  have hpos : ∀ x ∈ es, 0 < x :=
    fun x hx => Nat.zero_lt_of_lt (hShape.2.1 x (List.mem_append_left _ hx))
  have hp : ∀ x ∈ upper, 0 < x := by
    clear hShape hpass hm hne
    induction hcap with
    | nil => simp
    | @cons x y xs ys he hc ih =>
      exact List.forall_mem_cons.mpr ⟨(hpos x (by simp)).trans_le he,
        ih (fun z hz => hpos z (by simp [hz]))⟩
  have hprod : 0 < upper.prod := List.prod_pos hp
  have hcast : (h : ℚ) * shrink upper * 4^upper.length + 3^upper.length * upper.prod ≤
      upper.prod * 4^upper.length := by exact_mod_cast hm
  have hrat : (h : ℚ) * (upper.map decay).prod + (3/4:ℚ)^upper.length ≤ 1 := by
    rw [prod_decay upper hp, div_pow]
    have hp' : (0:ℚ) < upper.prod := by exact_mod_cast hprod
    have hfour : (0:ℚ) < 4^upper.length := by positivity
    field_simp
    nlinarith only [hcast]
  have hlength := hcap.length_eq
  apply dominated_last_increment es h hShape (by omega)
  exact ratio_dominance [] es upper h h (by simpa using hShape) hcap le_rfl (by simpa [hlength] using hrat)

def search (oracle : ℕ → ℕ → Bool) (h : ℕ) (caps : List ℕ)
    (suffix : List ℕ) (least : ℕ) : Bool :=
  let upper := caps.reverse ++ suffix
  let lower := List.replicate caps.length least ++ suffix
  if value ((upper++[h])++[1]) ≤ 293388480000 then true
  else if ratioPass upper h then true
  else if oracle (value ((lower++[h])++[1])) (G (upper++[h])) then true
  else
    match caps with
    | [] => false
    | u::us => (List.range (u+1-least)).all fun k =>
        search oracle h us ((least+k)::suffix) (least+k)

theorem search_sound {oracle : ℕ → ℕ → Bool}
    (horacle : ∀ x y, oracle x y = true →
      ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w)
    {caps rem suffix : List ℕ} {least h : ℕ}
    (hc : LE rem caps) (hsort : rem.Pairwise (· ≤ ·)) (hlo : ∀ e ∈ rem, least ≤ e)
    (hshape : Shape ((rem.reverse++suffix)++[h]))
    (hb : 293388480000 < value (((rem.reverse++suffix)++[h])++[1]))
    (hcheck : search oracle h caps suffix least = true) :
    Dominated ((rem.reverse++suffix)++[h]) := by
  induction hc generalizing suffix least with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at *
    change (if value ((suffix++[h])++[1]) ≤ 293388480000 then true
      else if ratioPass suffix h then true
      else if oracle (value ((suffix++[h])++[1])) (G (suffix++[h])) then true else false) =
      true at hcheck
    rw [if_neg (Nat.not_le.mpr hb)] at hcheck
    split_ifs at hcheck with hr ho
    · exact ratioPass_sound h hshape (le_refl suffix) hr
    · obtain ⟨w,hw,hv,hs⟩ := horacle _ _ ho
      exact ⟨w,hw,hv,G_eq_score _ ▸ hs⟩
  | @cons x u xs us hx hc ih =>
    have hhigh := le_append (le_reverse (List.Forall₂.cons hx hc)) (le_refl suffix)
    have hlow : LE (List.replicate (u::us).length least ++ suffix)
        ((x::xs).reverse++suffix) := by
      apply le_append _ (le_refl suffix)
      have hh := le_replicate (x::xs).reverse least (fun y hy => hlo y (List.mem_reverse.mp hy))
      simpa [hc.length_eq] using hh
    unfold search at hcheck
    dsimp only at hcheck
    split_ifs at hcheck with hbound hr ho
    · have hle := le_valueFrom (le_append (le_append hhigh (le_refl [h])) (le_refl [1])) 0
      unfold value at *
      omega
    · exact ratioPass_sound h hshape hhigh hr
    · obtain ⟨w,hw,hv,hs⟩ := horacle _ _ ho
      refine ⟨w,hw,lt_of_lt_of_le hv
        (le_valueFrom (le_append (le_append hlow (le_refl [h])) (le_refl [1])) 0),?_⟩
      rw [← G_eq_score]
      exact (le_G (le_append hhigh (le_refl [h])) hshape.2.1).trans hs
    · obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hsort
      have hlx := hlo x (by simp)
      have hv : x-least ∈ List.range (u+1-least) := List.mem_range.mpr (by omega)
      have hk := List.all_eq_true.mp hcheck (x-least) hv
      rw [show least+(x-least) = x by omega] at hk
      have hev : (x::xs).reverse++suffix = xs.reverse++(x::suffix) := by simp
      rw [hev] at hshape hb ⊢
      exact ih htail hfirst hshape hb hk

end A379773.FiniteBox

namespace A379773

def capPowers (r : ℕ) : List ℕ :=
  ([[4],
    [6,4],
    [7,4,3],
    [8,5,4,3],
    [8,5,4,3,3],
    [9,6,4,3,3,3],
    [9,6,4,4,3,3,3],
    [10,6,5,4,3,3,3,3],
    [10,7,5,4,3,3,3,3,3],
    [11,7,5,4,3,3,3,3,3,3],
    [11,7,5,4,4,3,3,3,3,3,3],
    [11,7,5,4,4,3,3,3,3,3,3,3],
    [11,7,5,4,4,3,3,3,3,3,3,3,3],
    [12,8,5,5,4,4,3,3,3,3,3,3,3,3],
    [12,8,6,5,4,4,3,3,3,3,3,3,3,3,3],
    [12,8,6,5,4,4,3,3,3,3,3,3,3,3,3,3]] : List (List ℕ))[r-1]!

def capBounds (r : ℕ) : List ℕ := (capPowers r).map (fun t=>2*t+1)

private theorem capPowers_length (r : ℕ) (hlo : 1≤r) (hhi : r≤16) :
    (capPowers r).length=r := by
  have all : ∀ j : Fin 16, (capPowers (j.val+1)).length=j.val+1 := by decide +kernel
  simpa only [show r-1+1=r by omega] using all ⟨r-1,by omega⟩

theorem capBounds_length (r : ℕ) (hlo : 1≤r) (hhi : r≤16) : (capBounds r).length=r := by
  simp [capBounds,capPowers_length r hlo hhi]

private theorem short_power_bound (r j : ℕ) (hl : 1≤r) (hh : r≤16) (hj : j<r) :
    prime r * prime (r+1) < prime j ^ (capPowers r)[j]! := by
  have all : ∀ r j : Fin 16, j.val ≤ r.val →
      shortPrimes[r.val+1]! * shortPrimes[r.val+2]! <
        shortPrimes[j.val]! ^ (capPowers (r.val+1))[j.val]! := by decide +kernel
  have hrow := all ⟨r-1,by omega⟩ ⟨j,by omega⟩ (by dsimp; omega)
  rw [short_prime_table _ (by omega),short_prime_table _ (by omega),short_prime_table _ (by omega)]
  simpa only [show r-1+1=r by omega, show r-1+2=r+1 by omega] using hrow

theorem finite_capped_forall₂ (es : List ℕ) (hc : Capped es) (hl : 1≤es.length)
    (hu : es.length≤16) : List.Forall₂ (·≤·) es (capBounds es.length) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨(capBounds_length _ hl hu).symm,?_⟩
  intro j hj hk
  have hlen := capPowers_length _ hl hu
  have hpow := short_power_bound _ j hl hu hj
  have h := hc ⟨j,hj⟩ _ hpow
  have hidx : j < (capPowers es.length).length := by rwa [hlen]
  simpa [capBounds,List.getElem?_eq_getElem hidx] using h

end A379773

namespace A379773

theorem finite_of_coverage (oracle : ℕ → ℕ → Bool)
    (hOracle : ∀ x y, oracle x y = true → ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w)
    (hCoverage : ∀ (r : ℕ), 1≤r → r≤16 → ∀ (h : ℕ), 2≤h → h≤(capBounds r)[r-1]! →
      FiniteBox.search oracle h (capBounds r).dropLast.reverse [] h = true)
    (es : List ℕ) (hs : Shape es) (hc : Capped es) (h16 : es.length≤16)
    (hb : 293388480000 < value (es++[1])) : Dominated es := by
  have hne : es ≠ [] := by rintro rfl; simp [Shape] at hs
  obtain ⟨xs,e,rfl⟩ : ∃xs e,xs++[e]=es := ⟨es.dropLast,es.getLast hne,List.dropLast_concat_getLast hne⟩
  let r := xs.length+1
  have hr : (xs++[e]).length = r := by simp [r]
  have h1 : 1≤r := by dsimp [r]; omega
  rw [hr] at h16
  have hlim := capBounds_length r h1 h16
  have hvec := finite_capped_forall₂ (xs++[e]) hc (hr ▸ h1) (hr ▸ h16)
  rw [hr] at hvec
  have ht : FiniteBox.LE xs (capBounds r).dropLast := by
    have hh := List.forall₂_take xs.length hvec
    rw [List.dropLast_eq_take,hlim]
    simpa [r] using hh
  have he2 := hs.2.1 e (by simp)
  have hh := List.forall₂_iff_get.mp hvec |>.2 xs.length (by simp) (by rw [hlim]; dsimp [r]; omega)
  have idx : r-1<(capBounds r).length := by rw [hlim]; omega
  have heu : e≤(capBounds r)[r-1]! := by
    simp only [List.get_eq_getElem,List.getElem_append_right le_rfl,Nat.sub_self,
      List.getElem_cons_zero] at hh
    simpa [r,List.getElem?_eq_getElem (show xs.length<(capBounds r).length by rw [hlim]; dsimp [r]; omega)] using hh
  have hpass := hCoverage r h1 h16 e he2 heu
  have hpair := List.pairwise_append.mp hs.1
  have hsort : xs.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hpair.1
  have hemin : ∀ a∈xs.reverse,e≤a := fun a ha => hpair.2.2 a (List.mem_reverse.mp ha) e (by simp)
  apply (by simpa only [List.reverse_reverse,List.append_nil] using
    (FiniteBox.search_sound hOracle (FiniteBox.le_reverse ht) hsort hemin
      (by simpa using hs) (by simpa using hb) hpass))

end A379773

namespace A379773.FiniteBox

structure Frame where
  p : ℕ
  cap : ℕ
  highValue : ℕ
  primeProduct : ℕ
  upperA : ℕ
  upperB : ℕ
  upperC : ℕ

def frame (caps : List ℕ) : Frame where
  p := prime (caps.length-1)
  cap := caps.headD 0
  highValue := value caps.reverse
  primeProduct := value (List.replicate caps.length 1)
  upperA := caps.prod
  upperB := shrink caps
  upperC := H caps

def packed : List ℕ → List Frame
  | [] => []
  | c::cs => frame (c::cs) :: packed cs

def fast (oracle : ℕ → ℕ → Bool) (h r : ℕ) (frames : List Frame)
    (least v a b c : ℕ) : Bool :=
  let f := frames.headD (frame [])
  if f.highValue*v ≤ 293388480000 then true
  else if (decide (0<r ∧ h*(f.upperB*b)*4^r + 3^r*(f.upperA*a) ≤ (f.upperA*a)*4^r) : Bool) then true
  else if oracle (f.primeProduct^least*v) ((f.upperA*a)*h-(f.upperC*c)*(h/2+1)) then true
  else
    match frames with
    | [] => false
    | f::fs => (List.range (f.cap+1-least)).all fun k =>
        fast oracle h r fs (least+k) (f.p^(least+k)*v)
          ((least+k)*a) ((least+k-1)*b) (((least+k)/2+1)*c)

theorem valueFrom_replicate (i n k : ℕ) :
    valueFrom i (List.replicate n k) = valueFrom i (List.replicate n 1)^k := by
  induction n generalizing i with
  | zero => simp [valueFrom]
  | succ n ih =>
    simp [List.replicate_succ,valueFrom,ih,Nat.mul_pow]

private theorem hv_append (x y : List ℕ) : value (x++y) = value x * valueFrom x.length y :=
  by simpa only [value,Nat.zero_add] using valueFrom_append 0 x y

private theorem halv_append (x y : List ℕ) : H (x++y) = H x * H y := by simp [H]
private theorem shrink_append (x y : List ℕ) : shrink (x++y) = shrink x * shrink y := by simp [shrink]
private theorem halv_reverse (x : List ℕ) : H x.reverse = H x := by simp [H]
private theorem shrink_reverse (x : List ℕ) : shrink x.reverse = shrink x := by simp [shrink]

theorem fast_eq_search (oracle : ℕ → ℕ → Bool) (h : ℕ)
    (caps suffix : List ℕ) (least : ℕ) :
    fast oracle h (caps.length+suffix.length) (packed caps) least
      (valueFrom caps.length ((suffix++[h])++[1])) suffix.prod (shrink suffix) (H suffix) =
    search oracle h caps suffix least := by
  induction caps generalizing suffix least with
  | nil =>
    simp only [packed, fast, List.headD_nil, frame, List.reverse_nil, List.length_nil,
      List.replicate_zero, List.prod_nil, Nat.zero_add, List.nil_append, search, ratioPass,
      shrink, H, value, valueFrom, List.map_nil, one_mul, one_pow, List.prod_append,
      List.prod_cons, List.map_append, List.map_cons, G, mul_one]
    rfl
  | cons u us ih =>
    have vhi :
        value ((((u::us).reverse++suffix)++[h])++[1]) =
        value (u::us).reverse * valueFrom (u::us).length ((suffix++[h])++[1]) := by
      rw [List.append_assoc, List.append_assoc, hv_append,List.length_reverse]
      simp [List.append_assoc]
    have vlo :
        value (((List.replicate (u::us).length least++suffix)++[h])++[1]) =
        value (List.replicate (u::us).length 1)^least * valueFrom (u::us).length ((suffix++[h])++[1]) := by
      rw [List.append_assoc, List.append_assoc, hv_append, List.length_replicate]
      simp only [value,valueFrom_replicate 0 _ least,List.append_assoc]
    have top :
        G (((u::us).reverse++suffix)++[h]) =
        ((u::us).prod*suffix.prod)*h-(H (u::us)*H suffix)*(h/2+1) := by
      simp only [G,List.prod_append,List.prod_reverse,halv_append,halv_reverse]
      simp [H]
    have guard :
        ratioPass ((u::us).reverse++suffix) h =
        decide (0<(u::us).length+suffix.length ∧
        h*(shrink (u::us)*shrink suffix)*4^((u::us).length+suffix.length) +
        3^((u::us).length+suffix.length)*((u::us).prod*suffix.prod) ≤
        ((u::us).prod*suffix.prod)*4^((u::us).length+suffix.length)) := by
      simp only [ratioPass,shrink_append,shrink_reverse,List.length_append,
        List.length_reverse,List.prod_append,List.prod_reverse]
    rw [search]
    simp only [vhi,vlo,top,guard]
    rw [show packed (u::us) = frame (u::us)::packed us by rfl,fast]
    simp only [List.headD_cons,frame]
    congr 1
    congr 1
    congr 1
    apply List.all_congr rfl
    intro k
    have hh := ih ((least+k)::suffix) (least+k)
    have hind : (u::us).length - 1 = us.length := by simp
    simp only [hind]
    simpa only [List.length_cons,
      List.cons_append,List.prod_cons,shrink,H,List.map_cons,valueFrom,
      Nat.succ_add, Nat.add_succ] using hh

end A379773.FiniteBox

namespace A379773.FiniteBank

structure Row where
  amount : ℕ
  benefit : ℕ
  exponents : List ℕ

def Row.Valid (r : Row) : Prop :=
  Admissible r.exponents ∧ value r.exponents = r.amount ∧
    score r.exponents = r.benefit

instance (es : List ℕ) : Decidable (Admissible es) := by
  unfold Admissible
  infer_instance

instance (r : Row) : Decidable (Row.Valid r) := by
  unfold Row.Valid
  infer_instance

inductive Tree where
  | empty
  | node (row : Row) (left right : Tree)

def Tree.Valid : Tree → Prop
  | .empty => True
  | .node r l h => r.Valid ∧ l.Valid ∧ h.Valid

def search (x y : ℕ) : Tree → Bool
  | .empty => false
  | .node r l h =>
      if r.amount < x then
        if y ≤ r.benefit then true else search x y h
      else search x y l

theorem search_sound (t : Tree) (ht : t.Valid) (x y : ℕ) :
    search x y t = true →
      ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w := by
  induction t with
  | empty => simp [search]
  | node r l h il ih =>
    obtain ⟨⟨ha, hv, hs⟩, hl, hh⟩ := ht
    by_cases hx : r.amount < x
    · by_cases hy : y ≤ r.benefit
      · intro _
        exact ⟨r.exponents, ha, hv ▸ hx, hs ▸ hy⟩
      · simpa only [search, if_pos hx, if_neg hy] using ih hh
    · simpa only [search, if_neg hx] using il hl

end A379773.FiniteBank

namespace A379773.FiniteBank

def cachedValueFrom (i : ℕ) : List ℕ → ℕ
  | [] => 1
  | e :: es => shortPrimes[i]! ^ e * cachedValueFrom (i+1) es

theorem valueFrom_cached (i : ℕ) (es : List ℕ) (hi : i + es.length ≤ 34) :
    valueFrom i es = cachedValueFrom i es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    simp only [List.length_cons] at hi
    rw [valueFrom, cachedValueFrom, short_prime_table i (by omega),
      ih (i+1) (by omega)]

end A379773.FiniteBank

namespace A379773.FiniteBox

def cachedFrame (caps : List ℕ) : Frame where
  p := shortPrimes[caps.length-1]!
  cap := caps.headD 0
  highValue := FiniteBank.cachedValueFrom 0 caps.reverse
  primeProduct := FiniteBank.cachedValueFrom 0 (List.replicate caps.length 1)
  upperA := caps.prod
  upperB := shrink caps
  upperC := H caps

def cachedPacked : List ℕ → List Frame
  | [] => []
  | c::cs => cachedFrame (c::cs)::cachedPacked cs

theorem frame_eq_cached (cs : List ℕ) (hs : cs.length ≤ 16) : frame cs = cachedFrame cs := by
  unfold frame cachedFrame value
  rw [short_prime_table (cs.length-1) (by omega),
    FiniteBank.valueFrom_cached 0 cs.reverse (by simp; omega),
    FiniteBank.valueFrom_cached 0 (List.replicate cs.length 1) (by simp; omega)]

theorem packed_eq_cached (cs : List ℕ) (hs : cs.length ≤ 16) :
    packed cs = cachedPacked cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hl : cs.length ≤ 16 := by simp only [List.length_cons] at hs; omega
    simp only [packed,cachedPacked,frame_eq_cached _ hs,ih hl]

end A379773.FiniteBox

namespace A379773.FiniteBox

def frames1 : List Frame := []

theorem frames1_correct : packed (capBounds 1).dropLast.reverse = frames1 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames2 : List Frame := [⟨2, 13, 8192, 2, 13, 12, 7⟩]

theorem frames2_correct : packed (capBounds 2).dropLast.reverse = frames2 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames3 : List Frame := [⟨3, 9, 644972544, 6, 135, 112, 40⟩,
  ⟨2, 15, 32768, 2, 15, 14, 8⟩]

theorem frames3_correct : packed (capBounds 3).dropLast.reverse = frames3 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames4 : List Frame := [⟨5, 9, 45349632000000000, 30, 1683, 1280, 270⟩,
  ⟨3, 11, 23219011584, 6, 187, 160, 54⟩,
  ⟨2, 17, 131072, 2, 17, 16, 9⟩]

theorem frames4_correct : packed (capBounds 4).dropLast.reverse = frames4 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames5 : List Frame := [⟨7, 7, 37347371986176000000000, 210, 11781, 7680, 1080⟩,
  ⟨5, 9, 45349632000000000, 30, 1683, 1280, 270⟩,
  ⟨3, 11, 23219011584, 6, 187, 160, 54⟩,
  ⟨2, 17, 131072, 2, 17, 16, 9⟩]

theorem frames5_correct : packed (capBounds 5).dropLast.reverse = frames5 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames6 : List Frame := [⟨11, 7, 26200606474627968531456000000000, 2310, 108927, 62208, 5600⟩,
  ⟨7, 7, 1344505391502336000000000, 210, 15561, 10368, 1400⟩,
  ⟨5, 9, 1632586752000000000, 30, 2223, 1728, 350⟩,
  ⟨3, 13, 835884417024, 6, 247, 216, 70⟩,
  ⟨2, 19, 524288, 2, 19, 18, 10⟩]

theorem frames6_correct : packed (capBounds 6).dropLast.reverse = frames6 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames7 : List Frame := [⟨13, 7, 80558410838391654451505060686848000000000, 30030, 980343, 497664, 28000⟩,
  ⟨11, 7, 1283829717256770458041344000000000, 2310, 140049, 82944, 7000⟩,
  ⟨7, 9, 65880764183614464000000000, 210, 20007, 13824, 1750⟩,
  ⟨5, 9, 1632586752000000000, 30, 2223, 1728, 350⟩,
  ⟨3, 13, 835884417024, 6, 247, 216, 70⟩,
  ⟨2, 19, 524288, 2, 19, 18, 10⟩]

theorem frames7_correct : packed (capBounds 7).dropLast.reverse = frames7 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames8 : List Frame := [⟨17, 7, 3305623140241444894190512945502567687270400000000000, 510510, 9270261, 4147200, 147840⟩,
  ⟨13, 7, 8055841083839165445150506068684800000000000, 30030, 1324323, 691200, 36960⟩,
  ⟨11, 7, 128382971725677045804134400000000000, 2310, 189189, 115200, 9240⟩,
  ⟨7, 9, 6588076418361446400000000000, 210, 27027, 19200, 2310⟩,
  ⟨5, 11, 163258675200000000000, 30, 3003, 2400, 462⟩,
  ⟨3, 13, 3343537668096, 6, 273, 240, 77⟩,
  ⟨2, 21, 2097152, 2, 21, 20, 11⟩]

theorem frames8_correct : packed (capBounds 8).dropLast.reverse = frames8 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames9 : List Frame := [⟨19, 7, 26593227943616351046984703235085531668270405501030400000000000, 9699690, 74875185, 29030400, 675840⟩,
  ⟨17, 7, 29750608262173004047714616509523109185433600000000000, 510510, 10696455, 4838400, 168960⟩,
  ⟨13, 7, 72502569754552489006354554618163200000000000, 30030, 1528065, 806400, 42240⟩,
  ⟨11, 7, 1155446745531093412237209600000000000, 2310, 218295, 134400, 10560⟩,
  ⟨7, 9, 59292687765253017600000000000, 210, 31185, 22400, 2640⟩,
  ⟨5, 11, 1469328076800000000000, 30, 3465, 2800, 528⟩,
  ⟨3, 15, 30091839012864, 6, 315, 280, 88⟩,
  ⟨2, 21, 2097152, 2, 21, 20, 11⟩]

theorem frames9_correct : packed (capBounds 9).dropLast.reverse = frames9 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames10 : List Frame := [⟨23, 7, 362181196881185733000234440778249765782605756507668362562355200000000000, 223092870, 574043085, 191600640, 2949120⟩,
  ⟨19, 7, 106372911774465404187938812940342126673081622004121600000000000, 9699690, 82006155, 31933440, 737280⟩,
  ⟨17, 7, 119002433048692016190858466038092436741734400000000000, 510510, 11715165, 5322240, 184320⟩,
  ⟨13, 7, 290010279018209956025418218472652800000000000, 30030, 1673595, 887040, 46080⟩,
  ⟨11, 7, 4621786982124373648948838400000000000, 2310, 239085, 147840, 11520⟩,
  ⟨7, 9, 237170751061012070400000000000, 210, 34155, 24640, 2880⟩,
  ⟨5, 11, 5877312307200000000000, 30, 3795, 3080, 576⟩,
  ⟨3, 15, 120367356051456, 6, 345, 308, 96⟩,
  ⟨2, 23, 8388608, 2, 23, 22, 12⟩]

theorem frames10_correct : packed (capBounds 10).dropLast.reverse = frames10 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames11 : List Frame := [⟨29, 7, 755957282565169686084654772142617893028238555899706778767376413466477772800000000000, 6469693230, 5166387765, 1532805120, 14745600⟩,
  ⟨23, 7, 43823924822623473693028367334168221659695296537427871870044979200000000000, 223092870, 738055395, 255467520, 3686400⟩,
  ⟨19, 7, 12871122324710313906740596365781397327442876262498713600000000000, 9699690, 105436485, 42577920, 921600⟩,
  ⟨17, 7, 14399294398891733959093874390609184845749862400000000000, 510510, 15062355, 7096320, 230400⟩,
  ⟨13, 7, 35091243761203404679075604435190988800000000000, 30030, 2151765, 1182720, 57600⟩,
  ⟨11, 9, 559236224837049211522809446400000000000, 2310, 307395, 197120, 14400⟩,
  ⟨7, 9, 237170751061012070400000000000, 210, 34155, 24640, 2880⟩,
  ⟨5, 11, 5877312307200000000000, 30, 3795, 3080, 576⟩,
  ⟨3, 15, 120367356051456, 6, 345, 308, 96⟩,
  ⟨2, 23, 8388608, 2, 23, 22, 12⟩]

theorem frames11_correct : packed (capBounds 11).dropLast.reverse = frames11 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames12 : List Frame := [⟨31, 7, 20798360999615701782482113224614478748209804614520535022277675499586386797405131980800000000000, 200560490130, 36164714355, 9196830720, 58982400⟩,
  ⟨29, 7, 755957282565169686084654772142617893028238555899706778767376413466477772800000000000, 6469693230, 5166387765, 1532805120, 14745600⟩,
  ⟨23, 7, 43823924822623473693028367334168221659695296537427871870044979200000000000, 223092870, 738055395, 255467520, 3686400⟩,
  ⟨19, 7, 12871122324710313906740596365781397327442876262498713600000000000, 9699690, 105436485, 42577920, 921600⟩,
  ⟨17, 7, 14399294398891733959093874390609184845749862400000000000, 510510, 15062355, 7096320, 230400⟩,
  ⟨13, 7, 35091243761203404679075604435190988800000000000, 30030, 2151765, 1182720, 57600⟩,
  ⟨11, 9, 559236224837049211522809446400000000000, 2310, 307395, 197120, 14400⟩,
  ⟨7, 9, 237170751061012070400000000000, 210, 34155, 24640, 2880⟩,
  ⟨5, 11, 5877312307200000000000, 30, 3795, 3080, 576⟩,
  ⟨3, 15, 120367356051456, 6, 345, 308, 96⟩,
  ⟨2, 23, 8388608, 2, 23, 22, 12⟩]

theorem frames12_correct : packed (capBounds 12).dropLast.reverse = frames12 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames13 : List Frame := [⟨37, 7, 1974427450983296861832161064409296127817892815371599858440287708335579263770677352424954515046400000000000, 7420738134810, 253153000485, 55180984320, 235929600⟩,
  ⟨31, 7, 20798360999615701782482113224614478748209804614520535022277675499586386797405131980800000000000, 200560490130, 36164714355, 9196830720, 58982400⟩,
  ⟨29, 7, 755957282565169686084654772142617893028238555899706778767376413466477772800000000000, 6469693230, 5166387765, 1532805120, 14745600⟩,
  ⟨23, 7, 43823924822623473693028367334168221659695296537427871870044979200000000000, 223092870, 738055395, 255467520, 3686400⟩,
  ⟨19, 7, 12871122324710313906740596365781397327442876262498713600000000000, 9699690, 105436485, 42577920, 921600⟩,
  ⟨17, 7, 14399294398891733959093874390609184845749862400000000000, 510510, 15062355, 7096320, 230400⟩,
  ⟨13, 7, 35091243761203404679075604435190988800000000000, 30030, 2151765, 1182720, 57600⟩,
  ⟨11, 9, 559236224837049211522809446400000000000, 2310, 307395, 197120, 14400⟩,
  ⟨7, 9, 237170751061012070400000000000, 210, 34155, 24640, 2880⟩,
  ⟨5, 11, 5877312307200000000000, 30, 3795, 3080, 576⟩,
  ⟨3, 15, 120367356051456, 6, 345, 308, 96⟩,
  ⟨2, 23, 8388608, 2, 23, 22, 12⟩]

theorem frames13_correct : packed (capBounds 13).dropLast.reverse = frames13 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames14 : List Frame := [⟨41, 7, 114634004264403226557280504662159097203313546243550285430878444498553025205836102430767000446379796502916040294400000000000, 304250263527210, 3430406600775, 687970713600, 1725235200⟩,
  ⟨37, 7, 588608413977336527261956527877441724440558934547319863398784810458169547798259249595517740207572582400000000000, 7420738134810, 490058085825, 114661785600, 431308800⟩,
  ⟨31, 7, 6200324187761434552586437666069169946501314112462403818701331509234695286495228325588172800000000000, 200560490130, 70008297975, 19110297600, 107827200⟩,
  ⟨29, 7, 225362961249198126136812942052068675798006365330596986059015186876972487716044800000000000, 6469693230, 10001185425, 3185049600, 26956800⟩,
  ⟨23, 7, 13064613172421219483470844756192893568301723022551847450410329019187200000000000, 223092870, 1428740775, 530841600, 6739200⟩,
  ⟨19, 7, 3837087502953339940621879626181287045667960499871066503577600000000000, 9699690, 204105825, 88473600, 1684800⟩,
  ⟨17, 7, 4292660049020008160949229457830847749475565979238400000000000, 510510, 29157975, 14745600, 421200⟩,
  ⟨13, 9, 10461261225114914189307302891801396817100800000000000, 30030, 4165425, 2457600, 105300⟩,
  ⟨11, 9, 986492700612554809126235863449600000000000, 2310, 462825, 307200, 21060⟩,
  ⟨7, 11, 418369204871625292185600000000000, 210, 51425, 38400, 4212⟩,
  ⟨5, 11, 211583243059200000000000, 30, 4675, 3840, 702⟩,
  ⟨3, 17, 4333224817852416, 6, 425, 384, 117⟩,
  ⟨2, 25, 33554432, 2, 25, 24, 13⟩]

theorem frames14_correct : packed (capBounds 14).dropLast.reverse = frames14 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames15 : List Frame := [⟨43, 7, 778991395619600006075236098906903101541742403454016393563369895863531709566088303835231817151585132791198343706396384747520000000000000, 13082761331670030, 28378818242775, 4953389137920, 8051097600⟩,
  ⟨41, 7, 2865850106610080663932012616553977430082838656088757135771961112463825630145902560769175011159494912572901007360000000000000, 304250263527210, 4054116891825, 825564856320, 2012774400⟩,
  ⟨37, 7, 14715210349433413181548913196936043111013973363682996584969620261454238694956481239887943505189314560000000000000, 7420738134810, 579159555975, 137594142720, 503193600⟩,
  ⟨31, 7, 155008104694035863814660941651729248662532852811560095467533287730867382162380708139704320000000000000, 200560490130, 82737079425, 22932357120, 125798400⟩,
  ⟨29, 7, 5634074031229953153420323551301716894950159133264924651475379671924312192901120000000000000, 6469693230, 11819582775, 3822059520, 31449600⟩,
  ⟨23, 7, 326615329310530487086771118904822339207543075563796186260258225479680000000000000, 223092870, 1688511825, 637009920, 7862400⟩,
  ⟨19, 7, 95927187573833498515546990654532176141699012496776662589440000000000000, 9699690, 241215975, 106168320, 1965600⟩,
  ⟨17, 7, 107316501225500204023730736445771193736889149480960000000000000, 510510, 34459425, 17694720, 491400⟩,
  ⟨13, 9, 261531530627872854732682572295034920427520000000000000, 30030, 4922775, 2949120, 122850⟩,
  ⟨11, 9, 24662317515313870228155896586240000000000000, 2310, 546975, 368640, 24570⟩,
  ⟨7, 11, 10459230121790632304640000000000000, 210, 60775, 46080, 4914⟩,
  ⟨5, 13, 5289581076480000000000000, 30, 5525, 4608, 819⟩,
  ⟨3, 17, 4333224817852416, 6, 425, 384, 117⟩,
  ⟨2, 25, 33554432, 2, 25, 24, 13⟩]

theorem frames15_correct : packed (capBounds 15).dropLast.reverse = frames15 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

def frames16 : List Frame := [⟨47, 7, 394655051662629104401729869977678152634650482687999294637431964576297790704120684213611993804317904261475129909691733533570520800501760000000000000, 614889782588491410, 198651727699425, 29720334827520, 32204390400⟩,
  ⟨43, 7, 778991395619600006075236098906903101541742403454016393563369895863531709566088303835231817151585132791198343706396384747520000000000000, 13082761331670030, 28378818242775, 4953389137920, 8051097600⟩,
  ⟨41, 7, 2865850106610080663932012616553977430082838656088757135771961112463825630145902560769175011159494912572901007360000000000000, 304250263527210, 4054116891825, 825564856320, 2012774400⟩,
  ⟨37, 7, 14715210349433413181548913196936043111013973363682996584969620261454238694956481239887943505189314560000000000000, 7420738134810, 579159555975, 137594142720, 503193600⟩,
  ⟨31, 7, 155008104694035863814660941651729248662532852811560095467533287730867382162380708139704320000000000000, 200560490130, 82737079425, 22932357120, 125798400⟩,
  ⟨29, 7, 5634074031229953153420323551301716894950159133264924651475379671924312192901120000000000000, 6469693230, 11819582775, 3822059520, 31449600⟩,
  ⟨23, 7, 326615329310530487086771118904822339207543075563796186260258225479680000000000000, 223092870, 1688511825, 637009920, 7862400⟩,
  ⟨19, 7, 95927187573833498515546990654532176141699012496776662589440000000000000, 9699690, 241215975, 106168320, 1965600⟩,
  ⟨17, 7, 107316501225500204023730736445771193736889149480960000000000000, 510510, 34459425, 17694720, 491400⟩,
  ⟨13, 9, 261531530627872854732682572295034920427520000000000000, 30030, 4922775, 2949120, 122850⟩,
  ⟨11, 9, 24662317515313870228155896586240000000000000, 2310, 546975, 368640, 24570⟩,
  ⟨7, 11, 10459230121790632304640000000000000, 210, 60775, 46080, 4914⟩,
  ⟨5, 13, 5289581076480000000000000, 30, 5525, 4608, 819⟩,
  ⟨3, 17, 4333224817852416, 6, 425, 384, 117⟩,
  ⟨2, 25, 33554432, 2, 25, 24, 13⟩]

theorem frames16_correct : packed (capBounds 16).dropLast.reverse = frames16 := by
  rw [packed_eq_cached _ (by decide +kernel)]
  rfl

end A379773.FiniteBox

namespace A379773.FiniteBank

/-- The cached short-prime table agrees with the unrestricted value on this row. -/
def Row.CachedValid (r : Row) : Prop :=
  r.exponents.length ≤ 34 ∧ Admissible r.exponents ∧
  cachedValueFrom 0 r.exponents = r.amount ∧ score r.exponents = r.benefit

instance (r : Row) : Decidable (Row.CachedValid r) := by
  unfold Row.CachedValid
  infer_instance

theorem Row.valid_of_cached (r : Row) (hc : r.CachedValid) : r.Valid := by
  obtain ⟨hlen,ha,hv,hs⟩ := hc
  exact ⟨ha,(valueFrom_cached 0 _ (by simpa using hlen)).trans hv,hs⟩

end A379773.FiniteBank

namespace A379773.FiniteBank

def row0 : Row := ⟨23051952000, 282, [7, 5, 3, 2, 2]⟩
theorem row0_valid : row0.Valid := Row.valid_of_cached row0 (by decide +kernel)

def row1 : Row := ⟨58677696000, 345, [9, 5, 3, 3, 1]⟩
theorem row1_valid : row1.Valid := Row.valid_of_cached row1 (by decide +kernel)

def row2 : Row := ⟨80681832000, 370, [6, 5, 3, 3, 2]⟩
theorem row2_valid : row2.Valid := Row.valid_of_cached row2 (by decide +kernel)

def row3 : Row := ⟨161363664000, 444, [7, 5, 3, 3, 2]⟩
theorem row3_valid : row3.Valid := Row.valid_of_cached row3 (by decide +kernel)

def row4 : Row := ⟨293388480000, 450, [9, 5, 4, 3, 1]⟩
theorem row4_valid : row4.Valid := Row.valid_of_cached row4 (by decide +kernel)

def row5 : Row := ⟨322727328000, 496, [8, 5, 3, 3, 2]⟩
theorem row5_valid : row5.Valid := Row.valid_of_cached row5 (by decide +kernel)

def row6 : Row := ⟨645454656000, 570, [9, 5, 3, 3, 2]⟩
theorem row6_valid : row6.Valid := Row.valid_of_cached row6 (by decide +kernel)

def row7 : Row := ⟨1290909312000, 622, [10, 5, 3, 3, 2]⟩
theorem row7_valid : row7.Valid := Row.valid_of_cached row7 (by decide +kernel)

def row8 : Row := ⟨1936363968000, 664, [9, 6, 3, 3, 2]⟩
theorem row8_valid : row8.Valid := Row.valid_of_cached row8 (by decide +kernel)

def row9 : Row := ⟨2581818624000, 696, [11, 5, 3, 3, 2]⟩
theorem row9_valid : row9.Valid := Row.valid_of_cached row9 (by decide +kernel)

def row10 : Row := ⟨5809091904000, 794, [9, 7, 3, 3, 2]⟩
theorem row10_valid : row10.Valid := Row.valid_of_cached row10 (by decide +kernel)

def row11 : Row := ⟨7100001216000, 847, [9, 5, 3, 3, 3]⟩
theorem row11_valid : row11.Valid := Row.valid_of_cached row11 (by decide +kernel)

def row12 : Row := ⟨12909093120000, 884, [11, 5, 4, 3, 2]⟩
theorem row12_valid : row12.Valid := Row.valid_of_cached row12 (by decide +kernel)

def row13 : Row := ⟨14200002432000, 928, [10, 5, 3, 3, 3]⟩
theorem row13_valid : row13.Valid := Row.valid_of_cached row13 (by decide +kernel)

def row14 : Row := ⟨21300003648000, 990, [9, 6, 3, 3, 3]⟩
theorem row14_valid : row14.Valid := Row.valid_of_cached row14 (by decide +kernel)

def row15 : Row := ⟨28400004864000, 1031, [11, 5, 3, 3, 3]⟩
theorem row15_valid : row15.Valid := Row.valid_of_cached row15 (by decide +kernel)

def row16 : Row := ⟨42600007296000, 1083, [10, 6, 3, 3, 3]⟩
theorem row16_valid : row16.Valid := Row.valid_of_cached row16 (by decide +kernel)

def row17 : Row := ⟨48409099200000, 1084, [9, 6, 5, 3, 2]⟩
theorem row17_valid : row17.Valid := Row.valid_of_cached row17 (by decide +kernel)

def row18 : Row := ⟨56800009728000, 1112, [12, 5, 3, 3, 3]⟩
theorem row18_valid : row18.Valid := Row.valid_of_cached row18 (by decide +kernel)

def row19 : Row := ⟨85200014592000, 1205, [11, 6, 3, 3, 3]⟩
theorem row19_valid : row19.Valid := Row.valid_of_cached row19 (by decide +kernel)

def row20 : Row := ⟨177500030400000, 1349, [9, 5, 5, 3, 3]⟩
theorem row20_valid : row20.Valid := Row.valid_of_cached row20 (by decide +kernel)

def row21 : Row := ⟨299975051376000, 1512, [7, 5, 3, 3, 3, 2]⟩
theorem row21_valid : row21.Valid := Row.valid_of_cached row21 (by decide +kernel)

def row22 : Row := ⟨399966735168000, 1520, [9, 4, 3, 3, 3, 2]⟩
theorem row22_valid : row22.Valid := Row.valid_of_cached row22 (by decide +kernel)

def row23 : Row := ⟨545409184320000, 1624, [9, 5, 4, 3, 2, 2]⟩
theorem row23_valid : row23.Valid := Row.valid_of_cached row23 (by decide +kernel)

def row24 : Row := ⟨599950102752000, 1704, [8, 5, 3, 3, 3, 2]⟩
theorem row24_valid : row24.Valid := Row.valid_of_cached row24 (by decide +kernel)

def row25 : Row := ⟨1199900205504000, 1942, [9, 5, 3, 3, 3, 2]⟩
theorem row25_valid : row25.Valid := Row.valid_of_cached row25 (by decide +kernel)

def row26 : Row := ⟨1799850308256000, 2004, [8, 6, 3, 3, 3, 2]⟩
theorem row26_valid : row26.Valid := Row.valid_of_cached row26 (by decide +kernel)

def row27 : Row := ⟨2999750513760000, 2200, [8, 5, 4, 3, 3, 2]⟩
theorem row27_valid : row27.Valid := Row.valid_of_cached row27 (by decide +kernel)

def row28 : Row := ⟨3599700616512000, 2288, [9, 6, 3, 3, 3, 2]⟩
theorem row28_valid : row28.Valid := Row.valid_of_cached row28 (by decide +kernel)

def row29 : Row := ⟨4499625770640000, 2298, [7, 6, 4, 3, 3, 2]⟩
theorem row29_valid : row29.Valid := Row.valid_of_cached row29 (by decide +kernel)

def row30 : Row := ⟨5999501027520000, 2512, [9, 5, 4, 3, 3, 2]⟩
theorem row30_valid : row30.Valid := Row.valid_of_cached row30 (by decide +kernel)

def row31 : Row := ⟨11999002055040000, 2756, [10, 5, 4, 3, 3, 2]⟩
theorem row31_valid : row31.Valid := Row.valid_of_cached row31 (by decide +kernel)

def row32 : Row := ⟨14398802466048000, 2795, [11, 6, 3, 3, 3, 2]⟩
theorem row32_valid : row32.Valid := Row.valid_of_cached row32 (by decide +kernel)

def row33 : Row := ⟨17998503082560000, 2952, [9, 6, 4, 3, 3, 2]⟩
theorem row33_valid : row33.Valid := Row.valid_of_cached row33 (by decide +kernel)

def row34 : Row := ⟨23998004110080000, 3068, [11, 5, 4, 3, 3, 2]⟩
theorem row34_valid : row34.Valid := Row.valid_of_cached row34 (by decide +kernel)

def row35 : Row := ⟨31197405343104000, 3196, [10, 5, 3, 3, 3, 3]⟩
theorem row35_valid : row35.Valid := Row.valid_of_cached row35 (by decide +kernel)

def row36 : Row := ⟨38996756678880000, 3304, [8, 5, 4, 3, 3, 3]⟩
theorem row36_valid : row36.Valid := Row.valid_of_cached row36 (by decide +kernel)

def row37 : Row := ⟨43196407398144000, 3309, [11, 7, 3, 3, 3, 2]⟩
theorem row37_valid : row37.Valid := Row.valid_of_cached row37 (by decide +kernel)

def row38 : Row := ⟨53995509247680000, 3504, [9, 7, 4, 3, 3, 2]⟩
theorem row38_valid : row38.Valid := Row.valid_of_cached row38 (by decide +kernel)

def row39 : Row := ⟨77993513357760000, 3748, [9, 5, 4, 3, 3, 3]⟩
theorem row39_valid : row39.Valid := Row.valid_of_cached row39 (by decide +kernel)

def row40 : Row := ⟨140388324043968000, 4027, [9, 7, 3, 3, 3, 3]⟩
theorem row40_valid : row40.Valid := Row.valid_of_cached row40 (by decide +kernel)

def row41 : Row := ⟨155987026715520000, 4124, [10, 5, 4, 3, 3, 3]⟩
theorem row41_valid : row41.Valid := Row.valid_of_cached row41 (by decide +kernel)

def row42 : Row := ⟨215982036990720000, 4278, [11, 7, 4, 3, 3, 2]⟩
theorem row42_valid : row42.Valid := Row.valid_of_cached row42 (by decide +kernel)

def row43 : Row := ⟨269977546238400000, 4446, [9, 7, 5, 3, 3, 2]⟩
theorem row43_valid : row43.Valid := Row.valid_of_cached row43 (by decide +kernel)

def row44 : Row := ⟨311974053431040000, 4568, [11, 5, 4, 3, 3, 3]⟩
theorem row44_valid : row44.Valid := Row.valid_of_cached row44 (by decide +kernel)

def row45 : Row := ⟨389967566788800000, 4707, [9, 5, 5, 3, 3, 3]⟩
theorem row45_valid : row45.Valid := Row.valid_of_cached row45 (by decide +kernel)

def row46 : Row := ⟨467961080146560000, 4854, [10, 6, 4, 3, 3, 3]⟩
theorem row46_valid : row46.Valid := Row.valid_of_cached row46 (by decide +kernel)

def row47 : Row := ⟨561553296175872000, 4908, [11, 7, 3, 3, 3, 3]⟩
theorem row47_valid : row47.Valid := Row.valid_of_cached row47 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row48 : Row := ⟨701941620219840000, 5196, [9, 7, 4, 3, 3, 3]⟩
theorem row48_valid : row48.Valid := Row.valid_of_cached row48 (by decide +kernel)

def row49 : Row := ⟨935922160293120000, 5382, [11, 6, 4, 3, 3, 3]⟩
theorem row49_valid : row49.Valid := Row.valid_of_cached row49 (by decide +kernel)

def row50 : Row := ⟨1169902700366400000, 5554, [9, 6, 5, 3, 3, 3]⟩
theorem row50_valid : row50.Valid := Row.valid_of_cached row50 (by decide +kernel)

def row51 : Row := ⟨1403883240439680000, 5718, [10, 7, 4, 3, 3, 3]⟩
theorem row51_valid : row51.Valid := Row.valid_of_cached row51 (by decide +kernel)

def row52 : Row := ⟨1559870267155200000, 5733, [11, 5, 5, 3, 3, 3]⟩
theorem row52_valid : row52.Valid := Row.valid_of_cached row52 (by decide +kernel)

def row53 : Row := ⟨1871844320586240000, 5820, [12, 6, 4, 3, 3, 3]⟩
theorem row53_valid : row53.Valid := Row.valid_of_cached row53 (by decide +kernel)

def row54 : Row := ⟨2183818374017280000, 5872, [11, 5, 4, 4, 3, 3]⟩
theorem row54_valid : row54.Valid := Row.valid_of_cached row54 (by decide +kernel)

def row55 : Row := ⟨2339805400732800000, 6114, [10, 6, 5, 3, 3, 3]⟩
theorem row55_valid : row55.Valid := Row.valid_of_cached row55 (by decide +kernel)

def row56 : Row := ⟨2807766480879360000, 6330, [11, 7, 4, 3, 3, 3]⟩
theorem row56_valid : row56.Valid := Row.valid_of_cached row56 (by decide +kernel)

def row57 : Row := ⟨3509708101099200000, 6513, [9, 7, 5, 3, 3, 3]⟩
theorem row57_valid : row57.Valid := Row.valid_of_cached row57 (by decide +kernel)

def row58 : Row := ⟨4679610801465600000, 6764, [11, 6, 5, 3, 3, 3]⟩
theorem row58_valid : row58.Valid := Row.valid_of_cached row58 (by decide +kernel)

def row59 : Row := ⟨6551455122051840000, 6900, [11, 6, 4, 4, 3, 3]⟩
theorem row59_valid : row59.Valid := Row.valid_of_cached row59 (by decide +kernel)

def row60 : Row := ⟨7019416202198400000, 7176, [10, 7, 5, 3, 3, 3]⟩
theorem row60_valid : row60.Valid := Row.valid_of_cached row60 (by decide +kernel)

def row61 : Row := ⟨11231065923517440000, 7464, [13, 7, 4, 3, 3, 3]⟩
theorem row61_valid : row61.Valid := Row.valid_of_cached row61 (by decide +kernel)

def row62 : Row := ⟨13524075216235584000, 7480, [9, 6, 3, 3, 3, 3, 2]⟩
theorem row62_valid : row62.Valid := Row.valid_of_cached row62 (by decide +kernel)

def row63 : Row := ⟨14038832404396800000, 7929, [11, 7, 5, 3, 3, 3]⟩
theorem row63_valid : row63.Valid := Row.valid_of_cached row63 (by decide +kernel)

def row64 : Row := ⟨19654365366155520000, 8124, [11, 7, 4, 4, 3, 3]⟩
theorem row64_valid : row64.Valid := Row.valid_of_cached row64 (by decide +kernel)

def row65 : Row := ⟨28077664808793600000, 8592, [12, 7, 5, 3, 3, 3]⟩
theorem row65_valid : row65.Valid := Row.valid_of_cached row65 (by decide +kernel)

def row66 : Row := ⟨45080250720785280000, 9092, [10, 5, 4, 3, 3, 3, 2]⟩
theorem row66_valid : row66.Valid := Row.valid_of_cached row66 (by decide +kernel)

def row67 : Row := ⟨49135913415388800000, 9204, [10, 7, 5, 4, 3, 3]⟩
theorem row67_valid : row67.Valid := Row.valid_of_cached row67 (by decide +kernel)

def row68 : Row := ⟨56155329617587200000, 9345, [13, 7, 5, 3, 3, 3]⟩
theorem row68_valid : row68.Valid := Row.valid_of_cached row68 (by decide +kernel)

def row69 : Row := ⟨67620376081177920000, 9768, [9, 6, 4, 3, 3, 3, 2]⟩
theorem row69_valid : row69.Valid := Row.valid_of_cached row69 (by decide +kernel)

def row70 : Row := ⟨112700626801963200000, 10422, [9, 5, 5, 3, 3, 3, 2]⟩
theorem row70_valid : row70.Valid := Row.valid_of_cached row70 (by decide +kernel)

def row71 : Row := ⟨135240752162355840000, 10758, [10, 6, 4, 3, 3, 3, 2]⟩
theorem row71_valid : row71.Valid := Row.valid_of_cached row71 (by decide +kernel)

def row72 : Row := ⟨202861128243533760000, 11520, [9, 7, 4, 3, 3, 3, 2]⟩
theorem row72_valid : row72.Valid := Row.valid_of_cached row72 (by decide +kernel)

def row73 : Row := ⟨338101880405889600000, 12364, [9, 6, 5, 3, 3, 3, 2]⟩
theorem row73_valid : row73.Valid := Row.valid_of_cached row73 (by decide +kernel)

def row74 : Row := ⟨450802507207852800000, 12726, [11, 5, 5, 3, 3, 3, 2]⟩
theorem row74_valid : row74.Valid := Row.valid_of_cached row74 (by decide +kernel)

def row75 : Row := ⟨676203760811779200000, 13638, [10, 6, 5, 3, 3, 3, 2]⟩
theorem row75_valid : row75.Valid := Row.valid_of_cached row75 (by decide +kernel)

def row76 : Row := ⟨1014305641217668800000, 14538, [9, 7, 5, 3, 3, 3, 2]⟩
theorem row76_valid : row76.Valid := Row.valid_of_cached row76 (by decide +kernel)

def row77 : Row := ⟨1352407521623558400000, 15098, [11, 6, 5, 3, 3, 3, 2]⟩
theorem row77_valid : row77.Valid := Row.valid_of_cached row77 (by decide +kernel)

def row78 : Row := ⟨1622889025948270080000, 15252, [12, 7, 4, 3, 3, 3, 2]⟩
theorem row78_valid : row78.Valid := Row.valid_of_cached row78 (by decide +kernel)

def row79 : Row := ⟨1893370530272981760000, 15540, [11, 6, 4, 4, 3, 3, 2]⟩
theorem row79_valid : row79.Valid := Row.valid_of_cached row79 (by decide +kernel)

def row80 : Row := ⟨2028611282435337600000, 16050, [10, 7, 5, 3, 3, 3, 2]⟩
theorem row80_valid : row80.Valid := Row.valid_of_cached row80 (by decide +kernel)

def row81 : Row := ⟨2704815043247116800000, 16372, [12, 6, 5, 3, 3, 3, 2]⟩
theorem row81_valid : row81.Valid := Row.valid_of_cached row81 (by decide +kernel)

def row82 : Row := ⟨3448639180140073920000, 17172, [9, 7, 4, 3, 3, 3, 3]⟩
theorem row82_valid : row82.Valid := Row.valid_of_cached row82 (by decide +kernel)

def row83 : Row := ⟨4057222564870675200000, 17748, [11, 7, 5, 3, 3, 3, 2]⟩
theorem row83_valid : row83.Valid := Row.valid_of_cached row83 (by decide +kernel)

def row84 : Row := ⟨5680111590818945280000, 18348, [11, 7, 4, 4, 3, 3, 2]⟩
theorem row84_valid : row84.Valid := Row.valid_of_cached row84 (by decide +kernel)

def row85 : Row := ⟨5747731966900123200000, 18374, [9, 6, 5, 3, 3, 3, 3]⟩
theorem row85_valid : row85.Valid := Row.valid_of_cached row85 (by decide +kernel)

def row86 : Row := ⟨6897278360280147840000, 18966, [10, 7, 4, 3, 3, 3, 3]⟩
theorem row86_valid : row86.Valid := Row.valid_of_cached row86 (by decide +kernel)

def row87 : Row := ⟨8114445129741350400000, 19260, [12, 7, 5, 3, 3, 3, 2]⟩
theorem row87_valid : row87.Valid := Row.valid_of_cached row87 (by decide +kernel)

def row88 : Row := ⟨9466852651364908800000, 19692, [11, 6, 5, 4, 3, 3, 2]⟩
theorem row88_valid : row88.Valid := Row.valid_of_cached row88 (by decide +kernel)

def row89 : Row := ⟨13794556720560295680000, 20946, [11, 7, 4, 3, 3, 3, 3]⟩
theorem row89_valid : row89.Valid := Row.valid_of_cached row89 (by decide +kernel)

def row90 : Row := ⟨16093649507320344960000, 21012, [10, 6, 4, 4, 3, 3, 3]⟩
theorem row90_valid : row90.Valid := Row.valid_of_cached row90 (by decide +kernel)

def row91 : Row := ⟨17243195900700369600000, 21507, [9, 7, 5, 3, 3, 3, 3]⟩
theorem row91_valid : row91.Valid := Row.valid_of_cached row91 (by decide +kernel)

def row92 : Row := ⟨22990927867600492800000, 22408, [11, 6, 5, 3, 3, 3, 3]⟩
theorem row92_valid : row92.Valid := Row.valid_of_cached row92 (by decide +kernel)

def row93 : Row := ⟨28400557954094726400000, 23172, [11, 7, 5, 4, 3, 3, 2]⟩
theorem row93_valid : row93.Valid := Row.valid_of_cached row93 (by decide +kernel)

def row94 : Row := ⟨34486391801400739200000, 23772, [10, 7, 5, 3, 3, 3, 3]⟩
theorem row94_valid : row94.Valid := Row.valid_of_cached row94 (by decide +kernel)

def row95 : Row := ⟨40234123768300862400000, 23928, [9, 6, 5, 4, 3, 3, 3]⟩
theorem row95_valid : row95.Valid := Row.valid_of_cached row95 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row96 : Row := ⟨45981855735200985600000, 24332, [12, 6, 5, 3, 3, 3, 3]⟩
theorem row96_valid : row96.Valid := Row.valid_of_cached row96 (by decide +kernel)

def row97 : Row := ⟨48280948521961034880000, 24684, [10, 7, 4, 4, 3, 3, 3]⟩
theorem row97_valid : row97.Valid := Row.valid_of_cached row97 (by decide +kernel)

def row98 : Row := ⟨56801115908189452800000, 25128, [12, 7, 5, 4, 3, 3, 2]⟩
theorem row98_valid : row98.Valid := Row.valid_of_cached row98 (by decide +kernel)

def row99 : Row := ⟨68972783602801478400000, 26223, [11, 7, 5, 3, 3, 3, 3]⟩
theorem row99_valid : row99.Valid := Row.valid_of_cached row99 (by decide +kernel)

def row100 : Row := ⟨96561897043922069760000, 27276, [11, 7, 4, 4, 3, 3, 3]⟩
theorem row100_valid : row100.Valid := Row.valid_of_cached row100 (by decide +kernel)

def row101 : Row := ⟨120702371304902587200000, 28020, [9, 7, 5, 4, 3, 3, 3]⟩
theorem row101_valid : row101.Valid := Row.valid_of_cached row101 (by decide +kernel)

def row102 : Row := ⟨137945567205602956800000, 28488, [12, 7, 5, 3, 3, 3, 3]⟩
theorem row102_valid : row102.Valid := Row.valid_of_cached row102 (by decide +kernel)

def row103 : Row := ⟨160936495073203449600000, 29172, [11, 6, 5, 4, 3, 3, 3]⟩
theorem row103_valid : row103.Valid := Row.valid_of_cached row103 (by decide +kernel)

def row104 : Row := ⟨206918350808404435200000, 29760, [11, 8, 5, 3, 3, 3, 3]⟩
theorem row104_valid : row104.Valid := Row.valid_of_cached row104 (by decide +kernel)

def row105 : Row := ⟨241404742609805174400000, 30948, [10, 7, 5, 4, 3, 3, 3]⟩
theorem row105_valid : row105.Valid := Row.valid_of_cached row105 (by decide +kernel)

def row106 : Row := ⟨321872990146406899200000, 31656, [12, 6, 5, 4, 3, 3, 3]⟩
theorem row106_valid : row106.Valid := Row.valid_of_cached row106 (by decide +kernel)

def row107 : Row := ⟨386247588175688279040000, 32184, [13, 7, 4, 4, 3, 3, 3]⟩
theorem row107_valid : row107.Valid := Row.valid_of_cached row107 (by decide +kernel)

def row108 : Row := ⟨482809485219610348800000, 34152, [11, 7, 5, 4, 3, 3, 3]⟩
theorem row108_valid : row108.Valid := Row.valid_of_cached row108 (by decide +kernel)

def row109 : Row := ⟨724214227829415523200000, 35072, [10, 8, 5, 4, 3, 3, 3]⟩
theorem row109_valid : row109.Valid := Row.valid_of_cached row109 (by decide +kernel)

def row110 : Row := ⟨965618970439220697600000, 37080, [12, 7, 5, 4, 3, 3, 3]⟩
theorem row110_valid : row110.Valid := Row.valid_of_cached row110 (by decide +kernel)

def row111 : Row := ⟨1448428455658831046400000, 38720, [11, 8, 5, 4, 3, 3, 3]⟩
theorem row111_valid : row111.Valid := Row.valid_of_cached row111 (by decide +kernel)

def row112 : Row := ⟨1931237940878441395200000, 40284, [13, 7, 5, 4, 3, 3, 3]⟩
theorem row112_valid : row112.Valid := Row.valid_of_cached row112 (by decide +kernel)

def row113 : Row := ⟨2896856911317662092800000, 42024, [12, 8, 5, 4, 3, 3, 3]⟩
theorem row113_valid : row113.Valid := Row.valid_of_cached row113 (by decide +kernel)

def row114 : Row := ⟨3379666396537272441600000, 42627, [11, 7, 5, 5, 3, 3, 3]⟩
theorem row114_valid : row114.Valid := Row.valid_of_cached row114 (by decide +kernel)

def row115 : Row := ⟨5310904337415713836800000, 44328, [11, 7, 5, 4, 4, 3, 3]⟩
theorem row115_valid : row115.Valid := Row.valid_of_cached row115 (by decide +kernel)

def row116 : Row := ⟨6759332793074544883200000, 46308, [12, 7, 5, 5, 3, 3, 3]⟩
theorem row116_valid : row116.Valid := Row.valid_of_cached row116 (by decide +kernel)

def row117 : Row := ⟨10621808674831427673600000, 48096, [12, 7, 5, 4, 4, 3, 3]⟩
theorem row117_valid : row117.Valid := Row.valid_of_cached row117 (by decide +kernel)

def row118 : Row := ⟨31865426024494283020800000, 54444, [12, 8, 5, 4, 4, 3, 3]⟩
theorem row118_valid : row118.Valid := Row.valid_of_cached row118 (by decide +kernel)

def row119 : Row := ⟨33796663965372724416000000, 54900, [12, 7, 6, 5, 3, 3, 3]⟩
theorem row119_valid : row119.Valid := Row.valid_of_cached row119 (by decide +kernel)

def row120 : Row := ⟨43452853669764931392000000, 56208, [12, 9, 6, 4, 3, 3, 3]⟩
theorem row120_valid : row120.Valid := Row.valid_of_cached row120 (by decide +kernel)

def row121 : Row := ⟨174294224164279335916800000, 74004, [11, 7, 5, 4, 3, 3, 3, 2]⟩
theorem row121_valid : row121.Valid := Row.valid_of_cached row121 (by decide +kernel)

def row122 : Row := ⟨348588448328558671833600000, 80424, [12, 7, 5, 4, 3, 3, 3, 2]⟩
theorem row122_valid : row122.Valid := Row.valid_of_cached row122 (by decide +kernel)

def row123 : Row := ⟨946168645463230680691200000, 90960, [12, 7, 5, 3, 3, 3, 3, 3]⟩
theorem row123_valid : row123.Valid := Row.valid_of_cached row123 (by decide +kernel)

def row124 : Row := ⟨1045765344985676015500800000, 91344, [12, 8, 5, 4, 3, 3, 3, 2]⟩
theorem row124_valid : row124.Valid := Row.valid_of_cached row124 (by decide +kernel)

def row125 : Row := ⟨1324636103648522952967680000, 95400, [12, 7, 4, 4, 3, 3, 3, 3]⟩
theorem row125_valid : row125.Valid := Row.valid_of_cached row125 (by decide +kernel)

def row126 : Row := ⟨2207726839414204921612800000, 102120, [12, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row126_valid : row126.Valid := Row.valid_of_cached row126 (by decide +kernel)

def row127 : Row := ⟨2838505936389692042073600000, 103472, [12, 8, 5, 3, 3, 3, 3, 3]⟩
theorem row127_valid : row127.Valid := Row.valid_of_cached row127 (by decide +kernel)

def row128 : Row := ⟨3311590259121307382419200000, 109824, [11, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row128_valid : row128.Valid := Row.valid_of_cached row128 (by decide +kernel)

def row129 : Row := ⟨6623180518242614764838400000, 119448, [12, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row129_valid : row129.Valid := Row.valid_of_cached row129 (by decide +kernel)

def row130 : Row := ⟨9934770777363922147257600000, 124880, [11, 8, 5, 4, 3, 3, 3, 3]⟩
theorem row130_valid : row130.Valid := Row.valid_of_cached row130 (by decide +kernel)

def row131 : Row := ⟨13246361036485229529676800000, 129636, [13, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row131_valid : row131.Valid := Row.valid_of_cached row131 (by decide +kernel)

def row132 : Row := ⟨19869541554727844294515200000, 135792, [12, 8, 5, 4, 3, 3, 3, 3]⟩
theorem row132_valid : row132.Valid := Row.valid_of_cached row132 (by decide +kernel)

def row133 : Row := ⟨33115902591213073824192000000, 142188, [12, 7, 6, 4, 3, 3, 3, 3]⟩
theorem row133_valid : row133.Valid := Row.valid_of_cached row133 (by decide +kernel)

def row134 : Row := ⟨39739083109455688589030400000, 147408, [13, 8, 5, 4, 3, 3, 3, 3]⟩
theorem row134_valid : row134.Valid := Row.valid_of_cached row134 (by decide +kernel)

def row135 : Row := ⟨46362263627698303353868800000, 149244, [12, 7, 5, 5, 3, 3, 3, 3]⟩
theorem row135_valid : row135.Valid := Row.valid_of_cached row135 (by decide +kernel)

def row136 : Row := ⟨59608624664183532883545600000, 153120, [12, 9, 5, 4, 3, 3, 3, 3]⟩
theorem row136_valid : row136.Valid := Row.valid_of_cached row136 (by decide +kernel)

def row137 : Row := ⟨72854985700668762413222400000, 156528, [12, 7, 5, 4, 4, 3, 3, 3]⟩
theorem row137_valid : row137.Valid := Row.valid_of_cached row137 (by decide +kernel)

def row138 : Row := ⟨99347707773639221472576000000, 161568, [12, 8, 6, 4, 3, 3, 3, 3]⟩
theorem row138_valid : row138.Valid := Row.valid_of_cached row138 (by decide +kernel)

def row139 : Row := ⟨109282478551003143619833600000, 163600, [11, 8, 5, 4, 4, 3, 3, 3]⟩
theorem row139_valid : row139.Valid := Row.valid_of_cached row139 (by decide +kernel)

def row140 : Row := ⟨139086790883094910061606400000, 169744, [12, 8, 5, 5, 3, 3, 3, 3]⟩
theorem row140_valid : row140.Valid := Row.valid_of_cached row140 (by decide +kernel)

def row141 : Row := ⟨218564957102006287239667200000, 177816, [12, 8, 5, 4, 4, 3, 3, 3]⟩
theorem row141_valid : row141.Valid := Row.valid_of_cached row141 (by decide +kernel)

def row142 : Row := ⟨437129914204012574479334400000, 193080, [13, 8, 5, 4, 4, 3, 3, 3]⟩
theorem row142_valid : row142.Valid := Row.valid_of_cached row142 (by decide +kernel)

def row143 : Row := ⟨655694871306018861719001600000, 200568, [12, 9, 5, 4, 4, 3, 3, 3]⟩
theorem row143_valid : row143.Valid := Row.valid_of_cached row143 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row144 : Row := ⟨1092824785510031436198336000000, 211320, [12, 8, 6, 4, 4, 3, 3, 3]⟩
theorem row144_valid : row144.Valid := Row.valid_of_cached row144 (by decide +kernel)

def row145 : Row := ⟨1529954699714044010677670400000, 222264, [12, 8, 5, 5, 4, 3, 3, 3]⟩
theorem row145_valid : row145.Valid := Row.valid_of_cached row145 (by decide +kernel)

def row146 : Row := ⟨2841344442326081734115673600000, 232260, [12, 8, 5, 4, 4, 4, 3, 3]⟩
theorem row146_valid : row146.Valid := Row.valid_of_cached row146 (by decide +kernel)

def row147 : Row := ⟨3059909399428088021355340800000, 241176, [13, 8, 5, 5, 4, 3, 3, 3]⟩
theorem row147_valid : row147.Valid := Row.valid_of_cached row147 (by decide +kernel)

def row148 : Row := ⟨3503662494150343210599513600000, 251496, [12, 7, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row148_valid : row148.Valid := Row.valid_of_cached row148 (by decide +kernel)

def row149 : Row := ⟨10510987482451029631798540800000, 286272, [12, 8, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row149_valid : row149.Valid := Row.valid_of_cached row149 (by decide +kernel)

def row150 : Row := ⟨15299546997140440106776704000000, 286848, [13, 8, 6, 5, 4, 3, 3, 3]⟩
theorem row150_valid : row150.Valid := Row.valid_of_cached row150 (by decide +kernel)

def row151 : Row := ⟨115620862306961325949783948800000, 377616, [12, 8, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row151_valid : row151.Valid := Row.valid_of_cached row151 (by decide +kernel)

def row152 : Row := ⟨231241724613922651899567897600000, 410160, [13, 8, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row152_valid : row152.Valid := Row.valid_of_cached row152 (by decide +kernel)

def row153 : Row := ⟨241752712096373681531366438400000, 427008, [12, 8, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row153_valid : row153.Valid := Row.valid_of_cached row153 (by decide +kernel)

def row154 : Row := ⟨483505424192747363062732876800000, 463200, [13, 8, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row154_valid : row154.Valid := Row.valid_of_cached row154 (by decide +kernel)

def row155 : Row := ⟨886426611020036832281676940800000, 494352, [12, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row155_valid : row155.Valid := Row.valid_of_cached row155 (by decide +kernel)

def row156 : Row := ⟨1329639916530055248422515411200000, 517120, [11, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row156_valid : row156.Valid := Row.valid_of_cached row156 (by decide +kernel)

def row157 : Row := ⟨1772853222040073664563353881600000, 536256, [13, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row157_valid : row157.Valid := Row.valid_of_cached row157 (by decide +kernel)

def row158 : Row := ⟨2659279833060110496845030822400000, 562800, [12, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row158_valid : row158.Valid := Row.valid_of_cached row158 (by decide +kernel)

def row159 : Row := ⟨3384537969349231541439130137600000, 578808, [13, 8, 5, 5, 3, 3, 3, 3, 3]⟩
theorem row159_valid : row159.Valid := Row.valid_of_cached row159 (by decide +kernel)

def row160 : Row := ⟨5318559666120220993690061644800000, 610608, [13, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row160_valid : row160.Valid := Row.valid_of_cached row160 (by decide +kernel)

def row161 : Row := ⟨7977839499180331490535092467200000, 634224, [12, 9, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row161_valid : row161.Valid := Row.valid_of_cached row161 (by decide +kernel)

def row162 : Row := ⟨10637119332240441987380123289600000, 656288, [14, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row162_valid : row162.Valid := Row.valid_of_cached row162 (by decide +kernel)

def row163 : Row := ⟨12409972554280515651943477171200000, 669852, [13, 7, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row163_valid : row163.Valid := Row.valid_of_cached row163 (by decide +kernel)

def row164 : Row := ⟨13296399165300552484225154112000000, 671184, [12, 8, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row164_valid : row164.Valid := Row.valid_of_cached row164 (by decide +kernel)

def row165 : Row := ⟨15955678998360662981070184934400000, 687936, [13, 9, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row165_valid : row165.Valid := Row.valid_of_cached row165 (by decide +kernel)

def row166 : Row := ⟨18614958831420773477915215756800000, 703536, [12, 8, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row166_valid : row166.Valid := Row.valid_of_cached row166 (by decide +kernel)

def row167 : Row := ⟨26592798330601104968450308224000000, 728352, [13, 8, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row167_valid : row167.Valid := Row.valid_of_cached row167 (by decide +kernel)

def row168 : Row := ⟨34570637829781436458985400691200000, 740616, [12, 8, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row168_valid : row168.Valid := Row.valid_of_cached row168 (by decide +kernel)

def row169 : Row := ⟨37229917662841546955830431513600000, 762960, [13, 8, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row169_valid : row169.Valid := Row.valid_of_cached row169 (by decide +kernel)

def row170 : Row := ⟨62049862771402578259717385856000000, 799488, [13, 7, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row170_valid : row170.Valid := Row.valid_of_cached row170 (by decide +kernel)

def row171 : Row := ⟨69141275659562872917970801382400000, 803688, [13, 8, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row171_valid : row171.Valid := Row.valid_of_cached row171 (by decide +kernel)

def row172 : Row := ⟨74459835325683093911660863027200000, 820256, [14, 8, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row172_valid : row172.Valid := Row.valid_of_cached row172 (by decide +kernel)

def row173 : Row := ⟨93074794157103867389576078784000000, 839328, [12, 8, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row173_valid : row173.Valid := Row.valid_of_cached row173 (by decide +kernel)

def row174 : Row := ⟨111689752988524640867491294540800000, 859044, [13, 9, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row174_valid : row174.Valid := Row.valid_of_cached row174 (by decide +kernel)

def row175 : Row := ⟨186149588314207734779152157568000000, 910368, [13, 8, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row175_valid : row175.Valid := Row.valid_of_cached row175 (by decide +kernel)

def row176 : Row := ⟨345706378297814364589854006912000000, 957888, [13, 8, 6, 4, 4, 4, 3, 3, 3]⟩
theorem row176_valid : row176.Valid := Row.valid_of_cached row176 (by decide +kernel)

def row177 : Row := ⟨372299176628415469558304315136000000, 978576, [14, 8, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row177_valid : row177.Valid := Row.valid_of_cached row177 (by decide +kernel)

def row178 : Row := ⟨483988929616940110425795609676800000, 1004136, [13, 8, 5, 5, 4, 4, 3, 3, 3]⟩
theorem row178_valid : row178.Valid := Row.valid_of_cached row178 (by decide +kernel)

def row179 : Row := ⟨558448764942623204337456472704000000, 1025208, [13, 9, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row179_valid : row179.Valid := Row.valid_of_cached row179 (by decide +kernel)

def row180 : Row := ⟨806648216028233517376326016128000000, 1051920, [13, 7, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row180_valid : row180.Valid := Row.valid_of_cached row180 (by decide +kernel)

def row181 : Row := ⟨930747941571038673895760787840000000, 1062720, [13, 8, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row181_valid : row181.Valid := Row.valid_of_cached row181 (by decide +kernel)

def row182 : Row := ⟨1209972324042350276064489024192000000, 1103616, [12, 8, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row182_valid : row182.Valid := Row.valid_of_cached row182 (by decide +kernel)

def row183 : Row := ⟨2047645471456285082570673733248000000, 1136208, [13, 8, 6, 5, 5, 3, 3, 3, 3]⟩
theorem row183_valid : row183.Valid := Row.valid_of_cached row183 (by decide +kernel)

def row184 : Row := ⟨2236454339603552927846670921638400000, 1169760, [12, 8, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row184_valid : row184.Valid := Row.valid_of_cached row184 (by decide +kernel)

def row185 : Row := ⟨2419944648084700552128978048384000000, 1197216, [13, 8, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row185_valid : row185.Valid := Row.valid_of_cached row185 (by decide +kernel)

def row186 : Row := ⟨4472908679207105855693341843276800000, 1269408, [13, 8, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row186_valid : row186.Valid := Row.valid_of_cached row186 (by decide +kernel)

def row187 : Row := ⟨4839889296169401104257956096768000000, 1286592, [14, 8, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row187_valid : row187.Valid := Row.valid_of_cached row187 (by decide +kernel)

def row188 : Row := ⟨7259833944254101656386934145152000000, 1348416, [13, 9, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row188_valid : row188.Valid := Row.valid_of_cached row188 (by decide +kernel)

def row189 : Row := ⟨12099723240423502760644890241920000000, 1397664, [13, 8, 7, 5, 4, 4, 3, 3, 3]⟩
theorem row189_valid : row189.Valid := Row.valid_of_cached row189 (by decide +kernel)

def row190 : Row := ⟨14519667888508203312773868290304000000, 1449312, [14, 9, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row190_valid : row190.Valid := Row.valid_of_cached row190 (by decide +kernel)

def row191 : Row := ⟨26619391128931706073418758532224000000, 1493856, [13, 8, 6, 5, 5, 4, 3, 3, 3]⟩
theorem row191_valid : row191.Valid := Row.valid_of_cached row191 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row192 : Row := ⟨31310360754449740989853392902937600000, 1590240, [13, 8, 5, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row192_valid : row192.Valid := Row.valid_of_cached row192 (by decide +kernel)

def row193 : Row := ⟨156551803772248704949266964514688000000, 1901088, [13, 8, 6, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row193_valid : row193.Valid := Row.valid_of_cached row193 (by decide +kernel)

def row194 : Row := ⟨2035173449039233164340470538690944000000, 2514816, [13, 8, 6, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row194_valid : row194.Valid := Row.valid_of_cached row194 (by decide +kernel)

def row195 : Row := ⟨4540002309395212443528741970925952000000, 2831328, [13, 8, 6, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row195_valid : row195.Valid := Row.valid_of_cached row195 (by decide +kernel)

def row196 : Row := ⟨6105520347117699493021411616072832000000, 2834496, [13, 9, 6, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row196_valid : row196.Valid := Row.valid_of_cached row196 (by decide +kernel)

def row197 : Row := ⟨8431432860305394537981949374576768000000, 2993472, [13, 8, 6, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row197_valid : row197.Valid := Row.valid_of_cached row197 (by decide +kernel)

def row198 : Row := ⟨11804006004427552353174729124407475200000, 3131088, [13, 8, 5, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row198_valid : row198.Valid := Row.valid_of_cached row198 (by decide +kernel)

def row199 : Row := ⟨13620006928185637330586225912777856000000, 3187368, [13, 9, 6, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row199_valid : row199.Valid := Row.valid_of_cached row199 (by decide +kernel)

def row200 : Row := ⟨19673343340712587255291215207345792000000, 3282768, [13, 7, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row200_valid : row200.Valid := Row.valid_of_cached row200 (by decide +kernel)

def row201 : Row := ⟨25294298580916183613945848123730304000000, 3371904, [13, 9, 6, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row201_valid : row201.Valid := Row.valid_of_cached row201 (by decide +kernel)

def row202 : Row := ⟨27240013856371274661172451825555712000000, 3428736, [14, 9, 6, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row202_valid : row202.Valid := Row.valid_of_cached row202 (by decide +kernel)

def row203 : Row := ⟨29510015011068880882936822811018688000000, 3450816, [12, 8, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row203_valid : row203.Valid := Row.valid_of_cached row203 (by decide +kernel)

def row204 : Row := ⟨35412018013282657059524187373222425600000, 3524640, [13, 9, 5, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row204_valid : row204.Valid := Row.valid_of_cached row204 (by decide +kernel)

def row205 : Row := ⟨50588597161832367227891696247460608000000, 3626016, [14, 9, 6, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row205_valid : row205.Valid := Row.valid_of_cached row205 (by decide +kernel)

def row206 : Row := ⟨59020030022137761765873645622037376000000, 3741696, [13, 8, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row206_valid : row206.Valid := Row.valid_of_cached row206 (by decide +kernel)

def row207 : Row := ⟨70824036026565314119048374746444851200000, 3791392, [14, 9, 5, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row207_valid : row207.Valid := Row.valid_of_cached row207 (by decide +kernel)

def row208 : Row := ⟨88530045033206642648810468433056064000000, 3885696, [12, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row208_valid : row208.Valid := Row.valid_of_cached row208 (by decide +kernel)

def row209 : Row := ⟨118040060044275523531747291244074752000000, 4024032, [14, 8, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row209_valid : row209.Valid := Row.valid_of_cached row209 (by decide +kernel)

def row210 : Row := ⟨177060090066413285297620936866112128000000, 4212576, [13, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row210_valid : row210.Valid := Row.valid_of_cached row210 (by decide +kernel)

def row211 : Row := ⟨295100150110688808829368228110186880000000, 4367232, [13, 8, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row211_valid : row211.Valid := Row.valid_of_cached row211 (by decide +kernel)

def row212 : Row := ⟨354120180132826570595241873732224256000000, 4530912, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row212_valid : row212.Valid := Row.valid_of_cached row212 (by decide +kernel)

def row213 : Row := ⟨531180270199239855892862810598336384000000, 4671504, [13, 10, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row213_valid : row213.Valid := Row.valid_of_cached row213 (by decide +kernel)

def row214 : Row := ⟨708240360265653141190483747464448512000000, 4857792, [15, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row214_valid : row214.Valid := Row.valid_of_cached row214 (by decide +kernel)

def row215 : Row := ⟨885300450332066426488104684330560640000000, 4915440, [13, 9, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row215_valid : row215.Valid := Row.valid_of_cached row215 (by decide +kernel)

def row216 : Row := ⟨1003340510376341950019851975574635392000000, 4938912, [13, 8, 6, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row216_valid : row216.Valid := Row.valid_of_cached row216 (by decide +kernel)

def row217 : Row := ⟨1062360540398479711785725621196672768000000, 5024136, [14, 10, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row217_valid : row217.Valid := Row.valid_of_cached row217 (by decide +kernel)

def row218 : Row := ⟨1239420630464892997083346558062784896000000, 5033376, [13, 9, 6, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row218_valid : row218.Valid := Row.valid_of_cached row218 (by decide +kernel)

def row219 : Row := ⟨1770600900664132852976209368661121280000000, 5287488, [14, 9, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row219_valid : row219.Valid := Row.valid_of_cached row219 (by decide +kernel)

def row220 : Row := ⟨2478841260929785994166693116125569792000000, 5413104, [14, 9, 6, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row220_valid : row220.Valid := Row.valid_of_cached row220 (by decide +kernel)

def row221 : Row := ⟨3010021531129025850059555926723906176000000, 5560992, [13, 9, 6, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row221_valid : row221.Valid := Row.valid_of_cached row221 (by decide +kernel)

def row222 : Row := ⟨3895321981461092276547660611054466816000000, 5655792, [14, 9, 6, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row222_valid : row222.Valid := Row.valid_of_cached row222 (by decide +kernel)

def row223 : Row := ⟨6020043062258051700119111853447812352000000, 5980224, [14, 9, 6, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row223_valid : row223.Valid := Row.valid_of_cached row223 (by decide +kernel)

def row224 : Row := ⟨56718248851274389057004573442777918336000000, 7724736, [13, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row224_valid : row224.Valid := Row.valid_of_cached row224 (by decide +kernel)

def row225 : Row := ⟨170154746553823167171013720328333755008000000, 8701056, [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row225_valid : row225.Valid := Row.valid_of_cached row225 (by decide +kernel)

def row226 : Row := ⟨340309493107646334342027440656667510016000000, 9360672, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row226_valid : row226.Valid := Row.valid_of_cached row226 (by decide +kernel)

def row227 : Row := ⟨811507252795156643430988512335130216192000000, 10531296, [14, 9, 6, 5, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row227_valid : row227.Valid := Row.valid_of_cached row227 (by decide +kernel)

def row228 : Row := ⟨1507084898048148052086121522908098972928000000, 11170464, [14, 9, 6, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row228_valid : row228.Valid := Row.valid_of_cached row228 (by decide +kernel)

def row229 : Row := ⟨2109918857267407272920570132071338562099200000, 11664736, [14, 9, 5, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row229_valid : row229.Valid := Row.valid_of_cached row229 (by decide +kernel)

def row230 : Row := ⟨3516531428779012121534283553452230936832000000, 12401952, [14, 8, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row230_valid : row230.Valid := Row.valid_of_cached row230 (by decide +kernel)

def row231 : Row := ⟨5274797143168518182301425330178346405248000000, 12973536, [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row231_valid : row231.Valid := Row.valid_of_cached row231 (by decide +kernel)

def row232 : Row := ⟨10549594286337036364602850660356692810496000000, 13960032, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row232_valid : row232.Valid := Row.valid_of_cached row232 (by decide +kernel)

def row233 : Row := ⟨21099188572674072729205701320713385620992000000, 14963712, [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row233_valid : row233.Valid := Row.valid_of_cached row233 (by decide +kernel)

def row234 : Row := ⟨31648782859011109093808551981070078431488000000, 15490632, [14, 10, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row234_valid : row234.Valid := Row.valid_of_cached row234 (by decide +kernel)

def row235 : Row := ⟨52747971431685181823014253301783464052480000000, 16289664, [14, 9, 7, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row235_valid : row235.Valid := Row.valid_of_cached row235 (by decide +kernel)

def row236 : Row := ⟨59781034289243206066082820408687925926144000000, 16425984, [14, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row236_valid : row236.Valid := Row.valid_of_cached row236 (by decide +kernel)

def row237 : Row := ⟨73847160004359254552219954622496849673472000000, 16703856, [14, 9, 6, 6, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row237_valid : row237.Valid := Row.valid_of_cached row237 (by decide +kernel)

def row238 : Row := ⟨89671551433864809099124230613031888889216000000, 17186112, [13, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row238_valid : row238.Valid := Row.valid_of_cached row238 (by decide +kernel)

def row239 : Row := ⟨116045537149707400010631357263923620915456000000, 17434512, [14, 9, 6, 5, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row239_valid : row239.Valid := Row.valid_of_cached row239 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row240 : Row := ⟨179343102867729618198248461226063777778432000000, 18490944, [14, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row240_valid : row240.Valid := Row.valid_of_cached row240 (by decide +kernel)

def row241 : Row := ⟨358686205735459236396496922452127555556864000000, 19821504, [15, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row241_valid : row241.Valid := Row.valid_of_cached row241 (by decide +kernel)

def row242 : Row := ⟨538029308603188854594745383678191333335296000000, 20514768, [14, 10, 6, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row242_valid : row242.Valid := Row.valid_of_cached row242 (by decide +kernel)

def row243 : Row := ⟨896715514338648090991242306130318888892160000000, 21577152, [14, 9, 7, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row243_valid : row243.Valid := Row.valid_of_cached row243 (by decide +kernel)

def row244 : Row := ⟨1255401720074107327387739228582446444449024000000, 22116960, [14, 9, 6, 6, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row244_valid : row244.Valid := Row.valid_of_cached row244 (by decide +kernel)

def row245 : Row := ⟨1972774131545025800180733073486701555562752000000, 23090304, [14, 9, 6, 5, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row245_valid : row245.Valid := Row.valid_of_cached row245 (by decide +kernel)

def row246 : Row := ⟨3407518954486862745766720763295211777790208000000, 24471168, [14, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3]⟩
theorem row246_valid : row246.Valid := Row.valid_of_cached row246 (by decide +kernel)

def row247 : Row := ⟨14442394577995402783141302554028312457569024000000, 28518432, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3, 2]⟩
theorem row247_valid : row247.Valid := Row.valid_of_cached row247 (by decide +kernel)

def row248 : Row := ⟨245520707825921847313402143418481311778673408000000, 37879104, [14, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row248_valid : row248.Valid := Row.valid_of_cached row248 (by decide +kernel)

def row249 : Row := ⟨491041415651843694626804286836962623557346816000000, 40609344, [15, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row249_valid : row249.Valid := Row.valid_of_cached row249 (by decide +kernel)

def row250 : Row := ⟨534368599385829902976228194499047560930053888000000, 42616032, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row250_valid : row250.Valid := Row.valid_of_cached row250 (by decide +kernel)

def row251 : Row := ⟨1068737198771659805952456388998095121860107776000000, 45673152, [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row251_valid : row251.Valid := Row.valid_of_cached row251 (by decide +kernel)

def row252 : Row := ⟨1816853237911821670119175861296761707162183219200000, 47240960, [14, 9, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row252_valid : row252.Valid := Row.valid_of_cached row252 (by decide +kernel)

def row253 : Row := ⟨2595504625588316671598822658995373867374547456000000, 48523584, [15, 9, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row253_valid : row253.Valid := Row.valid_of_cached row253 (by decide +kernel)

def row254 : Row := ⟨3028088729853036116865293102161269511936972032000000, 50268864, [14, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row254_valid : row254.Valid := Row.valid_of_cached row254 (by decide +kernel)

def row255 : Row := ⟨3633706475823643340238351722593523414324366438400000, 50629568, [15, 9, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row255_valid : row255.Valid := Row.valid_of_cached row255 (by decide +kernel)

def row256 : Row := ⟨4542133094779554175297939653241904267905458048000000, 52566912, [13, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row256_valid : row256.Valid := Row.valid_of_cached row256 (by decide +kernel)

def row257 : Row := ⟨6056177459706072233730586204322539023873944064000000, 53880384, [15, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row257_valid : row257.Valid := Row.valid_of_cached row257 (by decide +kernel)

def row258 : Row := ⟨9084266189559108350595879306483808535810916096000000, 56576064, [14, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row258_valid : row258.Valid := Row.valid_of_cached row258 (by decide +kernel)

def row259 : Row := ⟨18168532379118216701191758612967617071621832192000000, 60636864, [15, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row259_valid : row259.Valid := Row.valid_of_cached row259 (by decide +kernel)

def row260 : Row := ⟨27252798568677325051787637919451425607432748288000000, 62800656, [14, 10, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row260_valid : row260.Valid := Row.valid_of_cached row260 (by decide +kernel)

def row261 : Row := ⟨36337064758236433402383517225935234143243664384000000, 64646016, [16, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row261_valid : row261.Valid := Row.valid_of_cached row261 (by decide +kernel)

def row262 : Row := ⟨45421330947795541752979396532419042679054580480000000, 66014400, [14, 9, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row262_valid : row262.Valid := Row.valid_of_cached row262 (by decide +kernel)

def row263 : Row := ⟨54505597137354650103575275838902851214865496576000000, 67310736, [15, 10, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row263_valid : row263.Valid := Row.valid_of_cached row263 (by decide +kernel)

def row264 : Row := ⟨63589863326913758454171155145386659750676412672000000, 67746528, [14, 9, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row264_valid : row264.Valid := Row.valid_of_cached row264 (by decide +kernel)

def row265 : Row := ⟨90842661895591083505958793064838085358109160960000000, 70747392, [15, 9, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row265_valid : row265.Valid := Row.valid_of_cached row265 (by decide +kernel)

def row266 : Row := ⟨127179726653827516908342310290773319501352825344000000, 72612576, [15, 9, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row266_valid : row266.Valid := Row.valid_of_cached row266 (by decide +kernel)

def row267 : Row := ⟨172601057601623058661321706823192362180407405824000000, 75067008, [14, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row267_valid : row267.Valid := Row.valid_of_cached row267 (by decide +kernel)

def row268 : Row := ⟨199853856170300383713109344742643787787840154112000000, 75738144, [15, 9, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row268_valid : row268.Valid := Row.valid_of_cached row268 (by decide +kernel)

def row269 : Row := ⟨345202115203246117322643413646384724360814811648000000, 80458368, [15, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row269_valid : row269.Valid := Row.valid_of_cached row269 (by decide +kernel)

def row270 : Row := ⟨545055971373546501035752758389028512148654965760000000, 83733888, [16, 10, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row270_valid : row270.Valid := Row.valid_of_cached row270 (by decide +kernel)

def row271 : Row := ⟨599561568510901151139328034227931363363520462336000000, 84080976, [15, 10, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row271_valid : row271.Valid := Row.valid_of_cached row271 (by decide +kernel)

def row272 : Row := ⟨635898633269137584541711551453866597506764126720000000, 84725856, [15, 9, 7, 6, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row272_valid : row272.Valid := Row.valid_of_cached row272 (by decide +kernel)

def row273 : Row := ⟨690404230406492234645286827292769448721629623296000000, 85772352, [16, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row273_valid : row273.Valid := Row.valid_of_cached row273 (by decide +kernel)

def row274 : Row := ⟨15270651464648861137351673114199282148698149957376000000, 114947904, [14, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 2]⟩
theorem row274_valid : row274.Valid := Row.valid_of_cached row274 (by decide +kernel)

def row275 : Row := ⟨30541302929297722274703346228398564297396299914752000000, 123207744, [15, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 2]⟩
theorem row275_valid : row275.Valid := Row.valid_of_cached row275 (by decide +kernel)

def row276 : Row := ⟨73658436476541565486049246786137713893720488029696000000, 138584832, [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row276_valid : row276.Valid := Row.valid_of_cached row276 (by decide +kernel)

def row277 : Row := ⟨178884774300172373323262456480620162313321185214976000000, 147434304, [15, 9, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row277_valid : row277.Valid := Row.valid_of_cached row277 (by decide +kernel)

def row278 : Row := ⟨250438684020241322652567439072868227238649659300966400000, 153746240, [15, 9, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row278_valid : row278.Valid := Row.valid_of_cached row278 (by decide +kernel)

def row279 : Row := ⟨417397806700402204420945731788113712064416098834944000000, 163746624, [15, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row279_valid : row279.Valid := Row.valid_of_cached row279 (by decide +kernel)

def row280 : Row := ⟨626096710050603306631418597682170568096624148252416000000, 171937344, [14, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row280_valid : row280.Valid := Row.valid_of_cached row280 (by decide +kernel)

def row281 : Row := ⟨1252193420101206613262837195364341136193248296504832000000, 184257984, [15, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row281_valid : row281.Valid := Row.valid_of_cached row281 (by decide +kernel)

def row282 : Row := ⟨2504386840202413226525674390728682272386496593009664000000, 196475136, [16, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row282_valid : row282.Valid := Row.valid_of_cached row282 (by decide +kernel)

def row283 : Row := ⟨3756580260303619839788511586093023408579744889514496000000, 204603792, [15, 10, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row283_valid : row283.Valid := Row.valid_of_cached row283 (by decide +kernel)

def row284 : Row := ⟨6260967100506033066314185976821705680966241482524160000000, 214976640, [15, 9, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row284_valid : row284.Valid := Row.valid_of_cached row284 (by decide +kernel)

def row285 : Row := ⟨7930558327307641883997968903974160529223905877863936000000, 217627008, [15, 8, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row285_valid : row285.Valid := Row.valid_of_cached row285 (by decide +kernel)

def row286 : Row := ⟨8765353940708446292839860367550387953352738075533824000000, 220805856, [15, 9, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row286_valid : row286.Valid := Row.valid_of_cached row286 (by decide +kernel)

def row287 : Row := ⟨11895837490961462825996953355961240793835858816795904000000, 228513408, [14, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row287_valid : row287.Valid := Row.valid_of_cached row287 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row288 : Row := ⟨13774127621113272745891209149007752498125731261553152000000, 230206944, [15, 9, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row288_valid : row288.Valid := Row.valid_of_cached row288 (by decide +kernel)

def row289 : Row := ⟨23791674981922925651993906711922481587671717633591808000000, 244894848, [15, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row289_valid : row289.Valid := Row.valid_of_cached row289 (by decide +kernel)

def row290 : Row := ⟨47583349963845851303987813423844963175343435267183616000000, 261121152, [16, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row290_valid : row290.Valid := Row.valid_of_cached row290 (by decide +kernel)

def row291 : Row := ⟨71375024945768776955981720135767444763015152900775424000000, 271914528, [15, 10, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row291_valid : row291.Valid := Row.valid_of_cached row291 (by decide +kernel)

def row292 : Row := ⟨118958374909614628259969533559612407938358588167959040000000, 285724032, [15, 9, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row292_valid : row292.Valid := Row.valid_of_cached row292 (by decide +kernel)

def row293 : Row := ⟨166541724873460479563957346983457371113702023435142656000000, 293418432, [15, 9, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row293_valid : row293.Valid := Row.valid_of_cached row293 (by decide +kernel)

def row294 : Row := ⟨261708424801152182171932973831147297464388893969509888000000, 305945088, [15, 9, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row294_valid : row294.Valid := Row.valid_of_cached row294 (by decide +kernel)

def row295 : Row := ⟨356875124728843884779908600678837223815075764503877120000000, 317264160, [15, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row295_valid : row295.Valid := Row.valid_of_cached row295 (by decide +kernel)

def row296 : Row := ⟨547208524584227289995859854374217076516449505572611584000000, 325353216, [15, 9, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row296_valid : row296.Valid := Row.valid_of_cached row296 (by decide +kernel)

def row297 : Row := ⟨2315305633767131027922985974228666760821316100237434368000000, 372385344, [15, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row297_valid : row297.Valid := Row.valid_of_cached row297 (by decide +kernel)

def row298 : Row := ⟨43990807041575489530536733510344668455605005904511252992000000, 495593088, [15, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2]⟩
theorem row298_valid : row298.Valid := Row.valid_of_cached row298 (by decide +kernel)

def row299 : Row := ⟨99558142251986634200688396891832670715316592310209677824000000, 557471424, [15, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row299_valid : row299.Valid := Row.valid_of_cached row299 (by decide +kernel)

def row300 : Row := ⟨270229243255392292830439934420688677655859321984854839808000000, 593467008, [15, 9, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row300_valid : row300.Valid := Row.valid_of_cached row300 (by decide +kernel)

def row301 : Row := ⟨298674426755959902602065190675498012145949776930629033472000000, 619157904, [15, 10, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row301_valid : row301.Valid := Row.valid_of_cached row301 (by decide +kernel)

def row302 : Row := ⟨630534900929248683271026513648273581197005084631327959552000000, 659200128, [15, 8, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row302_valid : row302.Valid := Row.valid_of_cached row302 (by decide +kernel)

def row303 : Row := ⟨945802351393873024906539770472410371795507626946991939328000000, 692170368, [14, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row303_valid : row303.Valid := Row.valid_of_cached row303 (by decide +kernel)

def row304 : Row := ⟨1493372133779799513010325953377490060729748884653145167360000000, 722392080, [15, 10, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row304_valid : row304.Valid := Row.valid_of_cached row304 (by decide +kernel)

def row305 : Row := ⟨1891604702787746049813079540944820743591015253893983878656000000, 741729408, [15, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row305_valid : row305.Valid := Row.valid_of_cached row305 (by decide +kernel)

def row306 : Row := ⟨2837407054181619074719619311417231115386522880840975817984000000, 768707616, [14, 10, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row306_valid : row306.Valid := Row.valid_of_cached row306 (by decide +kernel)

def row307 : Row := ⟨3783209405575492099626159081889641487182030507787967757312000000, 790977792, [16, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row307_valid : row307.Valid := Row.valid_of_cached row307 (by decide +kernel)

def row308 : Row := ⟨5674814108363238149439238622834462230773045761681951635968000000, 823761696, [15, 10, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row308_valid : row308.Valid := Row.valid_of_cached row308 (by decide +kernel)

def row309 : Row := ⟨9458023513938730249065397704724103717955076269469919393280000000, 865378176, [15, 9, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row309_valid : row309.Valid := Row.valid_of_cached row309 (by decide +kernel)

def row310 : Row := ⟨11349628216726476298878477245668924461546091523363903271936000000, 878443008, [16, 10, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row310_valid : row310.Valid := Row.valid_of_cached row310 (by decide +kernel)

def row311 : Row := ⟨13241232919514222348691556786613745205137106777257887150592000000, 889163712, [15, 9, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row311_valid : row311.Valid := Row.valid_of_cached row311 (by decide +kernel)

def row312 : Row := ⟨14187035270908095373598096557086155576932614404204879089920000000, 896918304, [14, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row312_valid : row312.Valid := Row.valid_of_cached row312 (by decide +kernel)

def row313 : Row := ⟨17024442325089714448317715868503386692319137285045854907904000000, 906290976, [15, 11, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row313_valid : row313.Valid := Row.valid_of_cached row313 (by decide +kernel)

def row314 : Row := ⟨20807651730665206547943874950393028179501167792833822665216000000, 926815488, [15, 9, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row314_valid : row314.Valid := Row.valid_of_cached row314 (by decide +kernel)

def row315 : Row := ⟨28374070541816190747196193114172311153865228808409758179840000000, 961116960, [15, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row315_valid : row315.Valid := Row.valid_of_cached row315 (by decide +kernel)

def row316 : Row := ⟨39723698758542667046074670359841235615411320331773661451776000000, 987463728, [15, 10, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row316_valid : row316.Valid := Row.valid_of_cached row316 (by decide +kernel)

def row317 : Row := ⟨56748141083632381494392386228344622307730457616819516359680000000, 1024942848, [16, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row317_valid : row317.Valid := Row.valid_of_cached row317 (by decide +kernel)

def row318 : Row := ⟨62422955191995619643831624851179084538503503378501467995648000000, 1029359136, [15, 10, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row318_valid : row318.Valid := Row.valid_of_cached row318 (by decide +kernel)

def row319 : Row := ⟨85122211625448572241588579342516933461595686425229274539520000000, 1057352736, [15, 11, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row319_valid : row319.Valid := Row.valid_of_cached row319 (by decide +kernel)

def row320 : Row := ⟨130520724492354477437102488325192631307780052518684887627264000000, 1095676224, [15, 10, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row320_valid : row320.Valid := Row.valid_of_cached row320 (by decide +kernel)

def row321 : Row := ⟨141870352709080953735980965570861555769326144042048790899200000000, 1097726848, [15, 10, 8, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row321_valid : row321.Valid := Row.valid_of_cached row321 (by decide +kernel)

def row322 : Row := ⟨198618493792713335230373351799206178077056601658868307258880000000, 1152159408, [15, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row322_valid : row322.Valid := Row.valid_of_cached row322 (by decide +kernel)

def row323 : Row := ⟨312114775959978098219158124255895422692517516892507339978240000000, 1200835488, [15, 10, 7, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row323_valid : row323.Valid := Row.valid_of_cached row323 (by decide +kernel)

def row324 : Row := ⟨397236987585426670460746703598412356154113203317736614517760000000, 1228644864, [16, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row324_valid : row324.Valid := Row.valid_of_cached row324 (by decide +kernel)

def row325 : Row := ⟨652603622461772387185512441625963156538900262593424438136320000000, 1278381120, [15, 10, 7, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row325_valid : row325.Valid := Row.valid_of_cached row325 (by decide +kernel)

def row326 : Row := ⟨4178554788458131024037092705947109022592552695851810387951104000000, 1495068288, [15, 9, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row326_valid : row326.Valid := Row.valid_of_cached row326 (by decide +kernel)

def row327 : Row := ⟨4369606863439693375068213739582535917695245236495102759695360000000, 1535174784, [16, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row327_valid : row327.Valid := Row.valid_of_cached row327 (by decide +kernel)

def row328 : Row := ⟨12535664365374393072111278117841327067777658087555431163853312000000, 1660583712, [15, 10, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row328_valid : row328.Valid := Row.valid_of_cached row328 (by decide +kernel)

def row329 : Row := ⟨62678321826871965360556390589206635338888290437777155819266560000000, 1937906976, [15, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row329_valid : row329.Valid := Row.valid_of_cached row329 (by decide +kernel)

def row330 : Row := ⟨155046375045420124839271071457511150575144718451343490710817280000000, 2179614480, [15, 10, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row330_valid : row330.Valid := Row.valid_of_cached row330 (by decide +kernel)

def row331 : Row := ⟨420840160837568910278021479670387408703964235796503760500789760000000, 2321979168, [15, 10, 7, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row331_valid : row331.Valid := Row.valid_of_cached row331 (by decide +kernel)

def row332 : Row := ⟨438748252788103757523894734124446447372218033064440090734865920000000, 2323909296, [15, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row332_valid : row332.Valid := Row.valid_of_cached row332 (by decide +kernel)

def row333 : Row := ⟨589176225172596474389230071538542372185549930115105264701105664000000, 2487328032, [15, 10, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row333_valid : row333.Valid := Row.valid_of_cached row333 (by decide +kernel)

def row334 : Row := ⟨981960375287660790648716785897570620309249883525175441168509440000000, 2612552064, [15, 9, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row334_valid : row334.Valid := Row.valid_of_cached row334 (by decide +kernel)

def row335 : Row := ⟨1085324625317940873874897500202578054026013029159404434975720960000000, 2613961944, [15, 10, 7, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row335_valid : row335.Valid := Row.valid_of_cached row335 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row336 : Row := ⟨1472940562931491185973075178846355930463874825287763161752764160000000, 2708290848, [14, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row336_valid : row336.Valid := Row.valid_of_cached row336 (by decide +kernel)

def row337 : Row := ⟨2170649250635881747749795000405156108052026058318808869951441920000000, 2787792192, [16, 10, 7, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row337_valid : row337.Valid := Row.valid_of_cached row337 (by decide +kernel)

def row338 : Row := ⟨2945881125862982371946150357692711860927749650575526323505528320000000, 2902006560, [15, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row338_valid : row338.Valid := Row.valid_of_cached row338 (by decide +kernel)

def row339 : Row := ⟨4124233576208175320724610500769796605298849510805736852907739648000000, 2982692016, [15, 10, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row339_valid : row339.Valid := Row.valid_of_cached row339 (by decide +kernel)

def row340 : Row := ⟨5891762251725964743892300715385423721855499301151052647011056640000000, 3094976256, [16, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row340_valid : row340.Valid := Row.valid_of_cached row340 (by decide +kernel)

def row341 : Row := ⟨6873722627013625534541017501282994342164749184676228088179566080000000, 3133006272, [15, 9, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row341_valid : row341.Valid := Row.valid_of_cached row341 (by decide +kernel)

def row342 : Row := ⟨8248467152416350641449221001539593210597699021611473705815479296000000, 3180918528, [16, 10, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row342_valid : row342.Valid := Row.valid_of_cached row342 (by decide +kernel)

def row343 : Row := ⟨8837643377588947115838451073078135582783248951726578970516584960000000, 3192455712, [15, 11, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row343_valid : row343.Valid := Row.valid_of_cached row343 (by decide +kernel)

def row344 : Row := ⟨10310583940520438301811526251924491513247123777014342132269349120000000, 3247698096, [14, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row344_valid : row344.Valid := Row.valid_of_cached row344 (by decide +kernel)

def row345 : Row := ⟨13747445254027251069082035002565988684329498369352456176359132160000000, 3341320704, [16, 9, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row345_valid : row345.Valid := Row.valid_of_cached row345 (by decide +kernel)

def row346 : Row := ⟨20621167881040876603623052503848983026494247554028684264538698240000000, 3480044976, [15, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row346_valid : row346.Valid := Row.valid_of_cached row346 (by decide +kernel)

def row347 : Row := ⟨23877141756994699225247745004456717188572286641506897569465861120000000, 3483899712, [16, 10, 7, 6, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row347_valid : row347.Valid := Row.valid_of_cached row347 (by decide +kernel)

def row348 : Row := ⟨32404692384492806091407653934619830470205246156330789558560811520000000, 3626387616, [15, 10, 7, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row348_valid : row348.Valid := Row.valid_of_cached row348 (by decide +kernel)

def row349 : Row := ⟨41242335762081753207246105007697966052988495108057368529077396480000000, 3711397248, [16, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row349_valid : row349.Valid := Row.valid_of_cached row349 (by decide +kernel)

def row350 : Row := ⟨61863503643122629810869157511546949079482742662086052793616094720000000, 3828409776, [15, 11, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row350_valid : row350.Valid := Row.valid_of_cached row350 (by decide +kernel)

def row351 : Row := ⟨64809384768985612182815307869239660940410492312661579117121623040000000, 3867599616, [16, 10, 7, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row351_valid : row351.Valid := Row.valid_of_cached row351 (by decide +kernel)

def row352 : Row := ⟨82484671524163506414492210015395932105976990216114737058154792960000000, 3943744128, [17, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row352_valid : row352.Valid := Row.valid_of_cached row352 (by decide +kernel)

def row353 : Row := ⟨90733138676579857055941431016935525316574689237726210763970272256000000, 3975470208, [16, 10, 6, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row353_valid : row353.Valid := Row.valid_of_cached row353 (by decide +kernel)

def row354 : Row := ⟨123727007286245259621738315023093898158965485324172105587232189440000000, 4082965632, [16, 11, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row354_valid : row354.Valid := Row.valid_of_cached row354 (by decide +kernel)

def row355 : Row := ⟨151221897794299761759902385028225875527624482062877017939950453760000000, 4175405568, [16, 9, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row355_valid : row355.Valid := Row.valid_of_cached row355 (by decide +kernel)

def row356 : Row := ⟨206211678810408766036230525038489830264942475540286842645386982400000000, 4239638400, [16, 10, 8, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row356_valid : row356.Valid := Row.valid_of_cached row356 (by decide +kernel)

def row357 : Row := ⟨226832846691449642639853577542338813291436723094315526909925680640000000, 4348779696, [15, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row357_valid : row357.Valid := Row.valid_of_cached row357 (by decide +kernel)

def row358 : Row := ⟨453665693382899285279707155084677626582873446188631053819851361280000000, 4637985408, [16, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row358_valid : row358.Valid := Row.valid_of_cached row358 (by decide +kernel)

def row359 : Row := ⟨907331386765798570559414310169355253165746892377262107639702722560000000, 4928185728, [17, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row359_valid : row359.Valid := Row.valid_of_cached row359 (by decide +kernel)

def row360 : Row := ⟨948573722527880323766660415177053219218735387485319476168780119040000000, 4940042112, [16, 10, 7, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row360_valid : row360.Valid := Row.valid_of_cached row360 (by decide +kernel)

def row361 : Row := ⟨1360997080148697855839121465254032879748620338565893161459554083840000000, 5102057088, [16, 11, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row361_valid : row361.Valid := Row.valid_of_cached row361 (by decide +kernel)

def row362 : Row := ⟨2268328466914496426398535775423388132914367230943155269099256806400000000, 5298263040, [16, 10, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row362_valid : row362.Valid := Row.valid_of_cached row362 (by decide +kernel)

def row363 : Row := ⟨3175659853680294996957950085592743386080114123320417376738959528960000000, 5410608768, [16, 10, 7, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row363_valid : row363.Valid := Row.valid_of_cached row363 (by decide +kernel)

def row364 : Row := ⟨4990322627211892138076778705931453892411607908074941592018364974080000000, 5561590464, [16, 10, 7, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row364_valid : row364.Valid := Row.valid_of_cached row364 (by decide +kernel)

def row365 : Row := ⟨5897654013977690708636193016100809145577354800452203699658067696640000000, 5795054208, [16, 10, 7, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row365_valid : row365.Valid := Row.valid_of_cached row365 (by decide +kernel)

def row366 : Row := ⟨8274980082549117482796736354758827617346048768466653442727029050880000000, 5835362592, [15, 10, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row366_valid : row366.Valid := Row.valid_of_cached row366 (by decide +kernel)

def row367 : Row := ⟨10434310947806683561433264566947585411406089262338514237856581309440000000, 6173160192, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row367_valid : row367.Valid := Row.valid_of_cached row367 (by decide +kernel)

def row368 : Row := ⟨57924860577843822379577154483311793321422341379266574099089203356160000000, 6999275952, [15, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row368_valid : row368.Valid := Row.valid_of_cached row368 (by decide +kernel)

def row369 : Row := ⟨115849721155687644759154308966623586642844682758533148198178406712320000000, 7464779136, [16, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row369_valid : row369.Valid := Row.valid_of_cached row369 (by decide +kernel)

def row370 : Row := ⟨1274346932712564092350697398632859453071291510343864630179962473835520000000, 9331952256, [16, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row370_valid : row370.Valid := Row.valid_of_cached row370 (by decide +kernel)

def row371 : Row := ⟨3554757233356099836557208533028502684883076318327622389449369005962240000000, 10494990144, [16, 10, 7, 6, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row371_valid : row371.Valid := Row.valid_of_cached row371 (by decide +kernel)

def row372 : Row := ⟨6140035221251445172235178375231050092070768186202256854503455555752960000000, 11185128576, [16, 10, 7, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row372_valid : row372.Valid := Row.valid_of_cached row372 (by decide +kernel)

def row373 : Row := ⟨9648626776252270984940994589648793001825492864032117914219715873326080000000, 11654299392, [16, 10, 7, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row373_valid : row373.Valid := Row.valid_of_cached row373 (by decide +kernel)

def row374 : Row := ⟨13508077486753179378917392425508310202555690009644965079907602222656512000000, 11982013056, [16, 10, 6, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row374_valid : row374.Valid := Row.valid_of_cached row374 (by decide +kernel)

def row375 : Row := ⟨22513462477921965631528987375847183670926150016074941799846003704427520000000, 12583438848, [16, 9, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row375_valid : row375.Valid := Row.valid_of_cached row375 (by decide +kernel)

def row376 : Row := ⟨33770193716882948447293481063770775506389225024112412699769005556641280000000, 13106546352, [15, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row376_valid : row376.Valid := Row.valid_of_cached row376 (by decide +kernel)

def row377 : Row := ⟨67540387433765896894586962127541551012778450048224825399538011113282560000000, 13978889856, [16, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row377_valid : row377.Valid := Row.valid_of_cached row377 (by decide +kernel)

def row378 : Row := ⟨135080774867531793789173924255083102025556900096449650799076022226565120000000, 14853223296, [17, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row378_valid : row378.Valid := Row.valid_of_cached row378 (by decide +kernel)

def row379 : Row := ⟨141220810088783238961409102630314152117627668282651907653579477782318080000000, 14896525824, [16, 10, 7, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row379_valid : row379.Valid := Row.valid_of_cached row379 (by decide +kernel)

def row380 : Row := ⟨202621162301297690683760886382624653038335350144674476198614033339847680000000, 15377325696, [16, 11, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row380_valid : row380.Valid := Row.valid_of_cached row380 (by decide +kernel)

def row381 : Row := ⟨221918415853802232653642875561922239041986335872738712027053465086499840000000, 15521899008, [16, 10, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row381_valid : row381.Valid := Row.valid_of_cached row381 (by decide +kernel)

def row382 : Row := ⟨310685782195323125715100025786691134658780870221834196837874851121099776000000, 15957483264, [16, 10, 6, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row382_valid : row382.Valid := Row.valid_of_cached row382 (by decide +kernel)

def row383 : Row := ⟨337701937168829484472934810637707755063892250241124126997690055566412800000000, 15971289600, [16, 10, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row383_valid : row383.Valid := Row.valid_of_cached row383 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row384 : Row := ⟨472782712036361278262108734892790857089449150337573777796766077792977920000000, 16307957376, [16, 10, 7, 7, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row384_valid : row384.Valid := Row.valid_of_cached row384 (by decide +kernel)

def row385 : Row := ⟨517809636992205209525166709644485224431301450369723661396458085201832960000000, 16758844416, [16, 9, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row385_valid : row385.Valid := Row.valid_of_cached row385 (by decide +kernel)

def row386 : Row := ⟨742944261771424865840456583402957061140562950530473079394918122246108160000000, 16766682048, [16, 10, 7, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row386_valid : row386.Valid := Row.valid_of_cached row386 (by decide +kernel)

def row387 : Row := ⟨776714455488307814287750064466727836646952175554585492094687127802749440000000, 17455326048, [15, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row387_valid : row387.Valid := Row.valid_of_cached row387 (by decide +kernel)

def row388 : Row := ⟨878025036638956659629630507658040163166119850626922730193994144472673280000000, 17468758656, [16, 10, 7, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row388_valid : row388.Valid := Row.valid_of_cached row388 (by decide +kernel)

def row389 : Row := ⟨1553428910976615628575500128933455673293904351109170984189374255605498880000000, 18616875264, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row389_valid : row389.Valid := Row.valid_of_cached row389 (by decide +kernel)

def row390 : Row := ⟨3106857821953231257151000257866911346587808702218341968378748511210997760000000, 19781409024, [17, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row390_valid : row390.Valid := Row.valid_of_cached row390 (by decide +kernel)

def row391 : Row := ⟨4660286732929846885726500386800367019881713053327512952568122766816496640000000, 20479382784, [16, 11, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row391_valid : row391.Valid := Row.valid_of_cached row391 (by decide +kernel)

def row392 : Row := ⟨7767144554883078142877500644667278366469521755545854920946871278027494400000000, 21269552640, [16, 10, 8, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row392_valid : row392.Valid := Row.valid_of_cached row392 (by decide +kernel)

def row393 : Row := ⟨10874002376836309400028500902534189713057330457764196889325619789238492160000000, 21718566144, [16, 10, 7, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row393_valid : row393.Valid := Row.valid_of_cached row393 (by decide +kernel)

def row394 : Row := ⟨17087718020742771914330501418268012406232947862200880826083116811660487680000000, 22328272512, [16, 10, 7, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row394_valid : row394.Valid := Row.valid_of_cached row394 (by decide +kernel)

def row395 : Row := ⟨20194575842696003171481501676134923752820756564419222794461865322871485440000000, 23263812864, [16, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row395_valid : row395.Valid := Row.valid_of_cached row395 (by decide +kernel)

def row396 : Row := ⟨45049438418321853228689503739070214525523226182165958541491853412559467520000000, 24790035456, [16, 10, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row396_valid : row396.Valid := Row.valid_of_cached row396 (by decide +kernel)

def row397 : Row := ⟨235108088656939087090057215165972139075481784617870617215791816685336591360000000, 28069748352, [16, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row397_valid : row397.Valid := Row.valid_of_cached row397 (by decide +kernel)

def row398 : Row := ⟨5407486039109599003071315948817359198736081046211024195963211783762741601280000000, 37401700608, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row398_valid : row398.Valid := Row.valid_of_cached row398 (by decide +kernel)

def row399 : Row := ⟨13871377230759406138313375694792356205453425292454366415731717184434858890240000000, 42066548352, [16, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row399_valid : row399.Valid := Row.valid_of_cached row399 (by decide +kernel)

def row400 : Row := ⟨29003788755224212834655240089111290247766252884222766141984499567454704952320000000, 44842399488, [16, 10, 7, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row400_valid : row400.Valid := Row.valid_of_cached row400 (by decide +kernel)

def row401 : Row := ⟨45577382329638048740172520140032027532204111675207203937404213606000250639360000000, 46720206336, [16, 10, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row401_valid : row401.Valid := Row.valid_of_cached row401 (by decide +kernel)

def row402 : Row := ⟨63808335261493268236241528196044838545085756345290085512365899048400350895104000000, 48039268608, [16, 10, 6, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row402_valid : row402.Valid := Row.valid_of_cached row402 (by decide +kernel)

def row403 : Row := ⟨106347225435822113727069213660074730908476260575483475853943165080667251491840000000, 50448208896, [16, 9, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row403_valid : row403.Valid := Row.valid_of_cached row403 (by decide +kernel)

def row404 : Row := ⟨159520838153733170590603820490112096362714390863225213780914747621000877237760000000, 52546610016, [15, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row404_valid : row404.Valid := Row.valid_of_cached row404 (by decide +kernel)

def row405 : Row := ⟨319041676307466341181207640980224192725428781726450427561829495242001754475520000000, 56045438208, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row405_valid : row405.Valid := Row.valid_of_cached row405 (by decide +kernel)

def row406 : Row := ⟨638083352614932682362415281960448385450857563452900855123658990484003508951040000000, 59550236928, [17, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row406_valid : row406.Valid := Row.valid_of_cached row406 (by decide +kernel)

def row407 : Row := ⟨957125028922399023543622922940672578176286345179351282685488485726005263426560000000, 61651623168, [16, 11, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row407_valid : row407.Valid := Row.valid_of_cached row407 (by decide +kernel)

def row408 : Row := ⟨1595208381537331705906038204901120963627143908632252137809147476210008772377600000000, 64038174720, [16, 10, 8, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row408_valid : row408.Valid := Row.valid_of_cached row408 (by decide +kernel)

def row409 : Row := ⟨2233291734152264388268453486861569349078001472085152992932806466694012281328640000000, 65384103168, [16, 10, 7, 7, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row409_valid : row409.Valid := Row.valid_of_cached row409 (by decide +kernel)

def row410 : Row := ⟨3509458439382129752993284050782466119979716598990954703180124447662019299230720000000, 67230566784, [16, 10, 7, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row410_valid : row410.Valid := Row.valid_of_cached row410 (by decide +kernel)

def row411 : Row := ⟨4147541791997062435355699332742914505430574162443855558303783438146022808181760000000, 70042238208, [16, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row411_valid : row411.Valid := Row.valid_of_cached row411 (by decide +kernel)

def row412 : Row := ⟨9252208612916523894255021588426501589037434670067062399293055362018050879790080000000, 74662313472, [16, 10, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row412_valid : row412.Valid := Row.valid_of_cached row412 (by decide +kernel)

def row413 : Row := ⟨1187154077540082255535273632087414221131320496804122040957567551795488528403409920000000, 112426788096, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row413_valid : row413.Valid := Row.valid_of_cached row413 (by decide +kernel)

def row414 : Row := ⟨2374308155080164511070547264174828442262640993608244081915135103590977056806819840000000, 119458780416, [17, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row414_valid : row414.Valid := Row.valid_of_cached row414 (by decide +kernel)

def row415 : Row := ⟨3148539075215000764680508328579663803870023926306584543409200898240208705765565440000000, 126459414144, [16, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row415_valid : row415.Valid := Row.valid_of_cached row415 (by decide +kernel)

def row416 : Row := ⟨6297078150430001529361016657159327607740047852613169086818401796480417411531130880000000, 134365739904, [17, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row416_valid : row416.Valid := Row.valid_of_cached row416 (by decide +kernel)

def row417 : Row := ⟨6583308975449547053422881050666569771728231845913767681673783696320436384782545920000000, 134832865536, [16, 10, 7, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row417_valid : row417.Valid := Row.valid_of_cached row417 (by decide +kernel)

def row418 : Row := ⟨10345199818563573941093098793904609641287221472150206356915945808503542890372572160000000, 140469652992, [16, 10, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row418_valid : row418.Valid := Row.valid_of_cached row418 (by decide +kernel)

def row419 : Row := ⟨13166617950899094106845762101333139543456463691827535363347567392640872769565091840000000, 143264537856, [17, 10, 7, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row419_valid : row419.Valid := Row.valid_of_cached row419 (by decide +kernel)

def row420 : Row := ⟨14483279745989003517530338311466453497802110061010288899682324131904960046521601024000000, 144451466496, [16, 10, 6, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row420_valid : row420.Valid := Row.valid_of_cached row420 (by decide +kernel)

def row421 : Row := ⟨20690399637127147882186197587809219282574442944300412713831891617007085780745144320000000, 149251805184, [17, 10, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row421_valid : row421.Valid := Row.valid_of_cached row421 (by decide +kernel)

def row422 : Row := ⟨24138799576648339195883897185777422496336850101683814832803873553174933410869335040000000, 151687996416, [16, 9, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row422_valid : row422.Valid := Row.valid_of_cached row422 (by decide +kernel)

def row423 : Row := ⟨28966559491978007035060676622932906995604220122020577799364648263809920093043202048000000, 153484068096, [17, 10, 6, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row423_valid : row423.Valid := Row.valid_of_cached row423 (by decide +kernel)

def row424 : Row := ⟨36208199364972508793825845778666133744505275152525722249205810329762400116304002560000000, 158001113952, [15, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row424_valid : row424.Valid := Row.valid_of_cached row424 (by decide +kernel)

def row425 : Row := ⟨48277599153296678391767794371554844992673700203367629665607747106349866821738670080000000, 161171606016, [17, 9, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row425_valid : row425.Valid := Row.valid_of_cached row425 (by decide +kernel)

def row426 : Row := ⟨72416398729945017587651691557332267489010550305051444498411620659524800232608005120000000, 168525962496, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row426_valid : row426.Valid := Row.valid_of_cached row426 (by decide +kernel)

def row427 : Row := ⟨144832797459890035175303383114664534978021100610102888996823241319049600465216010240000000, 179062753536, [17, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row427_valid : row427.Valid := Row.valid_of_cached row427 (by decide +kernel)

def row428 : Row := ⟨217249196189835052762955074671996802467031650915154333495234861978574400697824015360000000, 185381842176, [16, 11, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row428_valid : row428.Valid := Row.valid_of_cached row428 (by decide +kernel)

def row429 : Row := ⟨289665594919780070350606766229329069956042201220205777993646482638099200930432020480000000, 189587602080, [18, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row429_valid : row429.Valid := Row.valid_of_cached row429 (by decide +kernel)

def row430 : Row := ⟨362081993649725087938258457786661337445052751525257222492058103297624001163040025600000000, 192573588480, [16, 10, 8, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row430_valid : row430.Valid := Row.valid_of_cached row430 (by decide +kernel)

def row431 : Row := ⟨434498392379670105525910149343993604934063301830308666990469723957148801395648030720000000, 196971814656, [17, 11, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row431_valid : row431.Valid := Row.valid_of_cached row431 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row432 : Row := ⟨724163987299450175876516915573322674890105503050514444984116206595248002326080051200000000, 204614568960, [17, 10, 8, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row432_valid : row432.Valid := Row.valid_of_cached row432 (by decide +kernel)

def row433 : Row := ⟨941413183489285228639471990245319477357137153965668778479351068573822403023904066560000000, 210628336896, [16, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row433_valid : row433.Valid := Row.valid_of_cached row433 (by decide +kernel)

def row434 : Row := ⟨1593160772058790386928337214261309884758232106711131778965055654509545605117376112640000000, 214825143168, [17, 10, 7, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row434_valid : row434.Valid := Row.valid_of_cached row434 (by decide +kernel)

def row435 : Row := ⟨1882826366978570457278943980490638954714274307931337556958702137147644806047808133120000000, 223795593216, [17, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row435_valid : row435.Valid := Row.valid_of_cached row435 (by decide +kernel)

def row436 : Row := ⟨2100075563168405510041899055162635757181305958846491890453936999126219206745632148480000000, 224571400704, [16, 10, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row436_valid : row436.Valid := Row.valid_of_cached row436 (by decide +kernel)

def row437 : Row := ⟨4200151126336811020083798110325271514362611917692983780907873998252438413491264296960000000, 238612990464, [17, 10, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row437_valid : row437.Valid := Row.valid_of_cached row437 (by decide +kernel)

def row438 : Row := ⟨5648479100935711371836831941471916864142822923794012670876106411442934418143424399360000000, 246175284096, [17, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row438_valid : row438.Valid := Row.valid_of_cached row438 (by decide +kernel)

def row439 : Row := ⟨325077213898723183950968443400864548758168360319375934353369765140606828244177334983680000000, 337723759872, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row439_valid : row439.Valid := Row.valid_of_cached row439 (by decide +kernel)

def row440 : Row := ⟨650154427797446367901936886801729097516336720638751868706739530281213656488354669967360000000, 358842131712, [17, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row440_valid : row440.Valid := Row.valid_of_cached row440 (by decide +kernel)

def row441 : Row := ⟨1893928115757778549975207452857210849286720012295494574058762979514839781944337516861440000000, 403646629248, [17, 10, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row441_valid : row441.Valid := Row.valid_of_cached row441 (by decide +kernel)

def row442 : Row := ⟨3960031514766264240857251946883259048508596389345125018486504411712846816792705717073920000000, 430438563072, [17, 10, 7, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row442_valid : row442.Valid := Row.valid_of_cached row442 (by decide +kernel)

def row443 : Row := ⟨6222906666061272378489967345102264219084937183256625029050221218405902140674251841116160000000, 448409330688, [17, 10, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row443_valid : row443.Valid := Row.valid_of_cached row443 (by decide +kernel)

def row444 : Row := ⟨8712069332485781329885954283143169906718912056559275040670309705768262996943952577562624000000, 461156873472, [17, 10, 6, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row444_valid : row444.Valid := Row.valid_of_cached row444 (by decide +kernel)

def row445 : Row := ⟨14520115554142968883143257138571949844531520094265458401117182842947104994906587629271040000000, 484241389056, [17, 9, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row445_valid : row445.Valid := Row.valid_of_cached row445 (by decide +kernel)

def row446 : Row := ⟨21780173331214453324714885707857924766797280141398187601675774264420657492359881443906560000000, 506357206272, [16, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row446_valid : row446.Valid := Row.valid_of_cached row446 (by decide +kernel)

def row447 : Row := ⟨43560346662428906649429771415715849533594560282796375203351548528841314984719762887813120000000, 538012369152, [17, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row447_valid : row447.Valid := Row.valid_of_cached row447 (by decide +kernel)

def row448 : Row := ⟨73863196514553363449033090661431223122182080479524288388291756201078751495829163157596160000000, 554966116128, [17, 11, 7, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row448_valid : row448.Valid := Row.valid_of_cached row448 (by decide +kernel)

def row449 : Row := ⟨80897786658796540920369575486329434848104183382336125377652875839276727828765273934510080000000, 560456420736, [17, 10, 7, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row449_valid : row449.Valid := Row.valid_of_cached row449 (by decide +kernel)

def row450 : Row := ⟨87120693324857813298859542831431699067189120565592750406703097057682629969439525775626240000000, 569643645600, [18, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row450_valid : row450.Valid := Row.valid_of_cached row450 (by decide +kernel)

def row451 : Row := ⟨113256901322315157288517405680861208787345856735270575528714026174987418960271383508314112000000, 576400303872, [17, 10, 6, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row451_valid : row451.Valid := Row.valid_of_cached row451 (by decide +kernel)

def row452 : Row := ⟨130681039987286719948289314247147548600783680848389125610054645586523944954159288663439360000000, 591819178752, [17, 11, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row452_valid : row452.Valid := Row.valid_of_cached row452 (by decide +kernel)

def row453 : Row := ⟨188761502203858595480862342801435347978909761225450959214523376958312364933785639180523520000000, 605240355456, [17, 9, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row453_valid : row453.Valid := Row.valid_of_cached row453 (by decide +kernel)

def row454 : Row := ⟨217801733312144533247148857078579247667972801413981876016757742644206574923598814439065600000000, 614814120960, [17, 10, 8, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row454_valid : row454.Valid := Row.valid_of_cached row454 (by decide +kernel)

def row455 : Row := ⟨242693359976389622761108726458988304544312550147008376132958627517830183486295821803530240000000, 616501199424, [17, 11, 7, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row455_valid : row455.Valid := Row.valid_of_cached row455 (by decide +kernel)

def row456 : Row := ⟨283142253305787893221293514202153021968364641838176438821785065437468547400678458770785280000000, 632888278272, [16, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row456_valid : row456.Valid := Row.valid_of_cached row456 (by decide +kernel)

def row457 : Row := ⟨339770703966945471865552217042583626362037570205811726586142078524962256880814150524942336000000, 634044137472, [17, 11, 6, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row457_valid : row457.Valid := Row.valid_of_cached row457 (by decide +kernel)

def row458 : Row := ⟨479163813286717973143727485572874344869540163110760127236867033817254464831917391765944320000000, 645514517376, [17, 10, 7, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row458_valid : row458.Valid := Row.valid_of_cached row458 (by decide +kernel)

def row459 : Row := ⟨566284506611575786442587028404306043936729283676352877643570130874937094801356917541570560000000, 672449766912, [17, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row459_valid : row459.Valid := Row.valid_of_cached row459 (by decide +kernel)

def row460 : Row := ⟨849426759917363679663880542606459065905093925514529316465355196312405642202035376312355840000000, 696178697472, [16, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row460_valid : row460.Valid := Row.valid_of_cached row460 (by decide +kernel)

def row461 : Row := ⟨1132569013223151572885174056808612087873458567352705755287140261749874189602713835083141120000000, 711987369120, [18, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row461_valid : row461.Valid := Row.valid_of_cached row461 (by decide +kernel)

def row462 : Row := ⟨1263250053210438292833463371055759636474242248201094880897194907336398134556873123746580480000000, 717075122688, [17, 10, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row462_valid : row462.Valid := Row.valid_of_cached row462 (by decide +kernel)

def row463 : Row := ⟨1698853519834727359327761085212918131810187851029058632930710392624811284404070752624711680000000, 739695007872, [17, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row463_valid : row463.Valid := Row.valid_of_cached row463 (by decide +kernel)

def row464 : Row := ⟨2831422533057878932212935142021530219683646418381764388217850654374685474006784587707852800000000, 768445486080, [17, 10, 8, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row464_valid : row464.Valid := Row.valid_of_cached row464 (by decide +kernel)

def row465 : Row := ⟨3397707039669454718655522170425836263620375702058117265861420785249622568808141505249423360000000, 783187431840, [18, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row465_valid : row465.Valid := Row.valid_of_cached row465 (by decide +kernel)

def row466 : Row := ⟨3963991546281030505098109198830142307557104985734470143504990916124559663609498422790993920000000, 784496856960, [17, 10, 7, 7, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row466_valid : row466.Valid := Row.valid_of_cached row466 (by decide +kernel)

def row467 : Row := ⟨5096560559504182077983283255638754395430563553087175898792131177874433853212212257874135040000000, 806904419328, [17, 12, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row467_valid : row467.Valid := Row.valid_of_cached row467 (by decide +kernel)

def row468 : Row := ⟨8494267599173636796638805426064590659050939255145293164653551963124056422020353763123558400000000, 845292134400, [17, 11, 8, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row468_valid : row468.Valid := Row.valid_of_cached row468 (by decide +kernel)

def row469 : Row := ⟨11891974638843091515294327596490426922671314957203410430514972748373678990828495268372981760000000, 862942560192, [17, 11, 7, 7, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row469_valid : row469.Valid := Row.valid_of_cached row469 (by decide +kernel)

def row470 : Row := ⟨16422250691735697806835023823724875274165149226614233451663533795373175749239350608705546240000000, 896245360128, [17, 10, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row470_valid : row470.Valid := Row.valid_of_cached row470 (by decide +kernel)

def row471 : Row := ⟨28880509837190365108571938448619608240773193467493996759822076674621791834869202794620098560000000, 924495557472, [17, 11, 7, 6, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row471_valid : row471.Valid := Row.valid_of_cached row471 (by decide +kernel)

def row472 : Row := ⟨49266752075207093420505071471174625822495447679842700354990601386119527247718051826116638720000000, 985870291968, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row472_valid : row472.Valid := Row.valid_of_cached row472 (by decide +kernel)

def row473 : Row := ⟨219587707525304118419775477706623597498850178385576527400095156133889068837972324717465937920000000, 1077457999104, [17, 10, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row473_valid : row473.Valid := Row.valid_of_cached row473 (by decide +kernel)

def row474 : Row := ⟨2854640197828953539457081210186106767485052319012494856201237029740557894893640221327057192960000000, 1346810552064, [17, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row474_valid : row474.Valid := Row.valid_of_cached row474 (by decide +kernel)

def row475 : Row := ⟨8563920593486860618371243630558320302455156957037484568603711089221673684680920663981171578880000000, 1481513370624, [17, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row475_valid : row475.Valid := Row.valid_of_cached row475 (by decide +kernel)

def row476 : Row := ⟨26436450527720308865406882511723510498883310606507017581341890753684297026623711614898399221760000000, 1666457241696, [17, 11, 7, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row476_valid : row476.Valid := Row.valid_of_cached row476 (by decide +kernel)

def row477 : Row := ⟨46772181702889777223412176751510826267255087996127800336220268256518371662488105164820244776960000000, 1777265028864, [17, 11, 7, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row477_valid : row477.Valid := Row.valid_of_cached row477 (by decide +kernel)

def row478 : Row := ⟨86862623162509586272051185395662963067759449135665914910123355333534118801763623877523311728640000000, 1851363519168, [17, 11, 7, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row478_valid : row478.Valid := Row.valid_of_cached row478 (by decide +kernel)

def row479 : Row := ⟨121607672427513420780871659553928148294863228789932280874172697466947766322469073428532636420096000000, 1904116852224, [17, 11, 6, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row479_valid : row479.Valid := Row.valid_of_cached row479 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row480 : Row := ⟨202679454045855701301452765923213580491438714649887134790287829111579610537448455714221060700160000000, 2019475298304, [17, 10, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row480_valid : row480.Valid := Row.valid_of_cached row480 (by decide +kernel)

def row481 : Row := ⟨304019181068783551952179148884820370737158071974830702185431743667369415806172683571331591050240000000, 2090741716224, [16, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row481_valid : row481.Valid := Row.valid_of_cached row481 (by decide +kernel)

def row482 : Row := ⟨608038362137567103904358297769640741474316143949661404370863487334738831612345367142663182100480000000, 2221423357824, [17, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row482_valid : row482.Valid := Row.valid_of_cached row482 (by decide +kernel)

def row483 : Row := ⟨1216076724275134207808716595539281482948632287899322808741726974669477663224690734285326364200960000000, 2352057225120, [18, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row483_valid : row483.Valid := Row.valid_of_cached row483 (by decide +kernel)

def row484 : Row := ⟨1356393269383803539478953125793813961750397551887706209750387779439032778212155049779787098531840000000, 2369084207616, [17, 11, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row484_valid : row484.Valid := Row.valid_of_cached row484 (by decide +kernel)

def row485 : Row := ⟨1824115086412701311713074893308922224422948431848984213112590462004216494837036101427989546301440000000, 2423299756032, [17, 12, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row485_valid : row485.Valid := Row.valid_of_cached row485 (by decide +kernel)

def row486 : Row := ⟨2519016071712778001889484376474225928965024024934311532393577304672489445251145092448176040130560000000, 2467864718592, [17, 11, 7, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row486_valid : row486.Valid := Row.valid_of_cached row486 (by decide +kernel)

def row487 : Row := ⟨3040191810687835519521791488848203707371580719748307021854317436673694158061726835713315910502400000000, 2538622371840, [17, 11, 8, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row487_valid : row487.Valid := Row.valid_of_cached row487 (by decide +kernel)

def row488 : Row := ⟨4256268534962969727330508084387485190320213007647629830596044411343171821286417569998642274703360000000, 2591590688064, [17, 11, 7, 7, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row488_valid : row488.Valid := Row.valid_of_cached row488 (by decide +kernel)

def row489 : Row := ⟨5877704167329815337742130211773193834251722724846726908918347044235808705586005215712410760304640000000, 2691925065216, [17, 10, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row489_valid : row489.Valid := Row.valid_of_cached row489 (by decide +kernel)

def row490 : Row := ⟨8816556250994723006613195317659790751377584087270090363377520566353713058379007823568616140456960000000, 2786920413696, [16, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row490_valid : row490.Valid := Row.valid_of_cached row490 (by decide +kernel)

def row491 : Row := ⟨17633112501989446013226390635319581502755168174540180726755041132707426116758015647137232280913920000000, 2961118365696, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row491_valid : row491.Valid := Row.valid_of_cached row491 (by decide +kernel)

def row492 : Row := ⟨35266225003978892026452781270639163005510336349080361453510082265414852233516031294274464561827840000000, 3135244656960, [18, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row492_valid : row492.Valid := Row.valid_of_cached row492 (by decide +kernel)

def row493 : Row := ⟨52899337505968338039679171905958744508265504523620542180265123398122278350274046941411696842741760000000, 3230204175360, [17, 12, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row493_valid : row493.Valid := Row.valid_of_cached row493 (by decide +kernel)

def row494 : Row := ⟨88165562509947230066131953176597907513775840872700903633775205663537130583790078235686161404569600000000, 3383914506240, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row494_valid : row494.Valid := Row.valid_of_cached row494 (by decide +kernel)

def row495 : Row := ⟨123431787513926122092584734447237070519286177221781265087285287928951982817306109529960625966397440000000, 3454533248256, [17, 11, 7, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row495_valid : row495.Valid := Row.valid_of_cached row495 (by decide +kernel)

def row496 : Row := ⟨193964237521883906145490296988515396530306849919941987994305452459781687284338172118509555090053120000000, 3552937544448, [17, 11, 7, 6, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row496_valid : row496.Valid := Row.valid_of_cached row496 (by decide +kernel)

def row497 : Row := ⟨299762912533820582224848640800432885546837858967183072354835699256026243984886266001332948775536640000000, 3701028352896, [17, 11, 7, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row497_valid : row497.Valid := Row.valid_of_cached row497 (by decide +kernel)

def row498 : Row := ⟨546626487561672826410018109694907026585410213410745602529406275113930209619498485061254200708331520000000, 3946988657664, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row498_valid : row498.Valid := Row.valid_of_cached row498 (by decide +kernel)

def row499 : Row := ⟨3240236431831095096706325368814415511316630731107745623892331524006823233662188461503252097413457920000000, 4447093436928, [17, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row499_valid : row499.Valid := Row.valid_of_cached row499 (by decide +kernel)

def row500 : Row := ⟨93966856523101757804483435695618049828182291202124623092877614196197873776203465383594310824990279680000000, 5928606807552, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row500_valid : row500.Valid := Row.valid_of_cached row500 (by decide +kernel)

def row501 : Row := ⟨236537259523669942059561751923452332326114043370865430544140201252498096057339757689737403111182428160000000, 6668946764928, [17, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row501_valid : row501.Valid := Row.valid_of_cached row501 (by decide +kernel)

def row502 : Row := ⟨527660040475879101517483908136932125958254404442699806598466602794034214281757921000183437709560801280000000, 7112675123712, [17, 11, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row502_valid : row502.Valid := Row.valid_of_cached row502 (by decide +kernel)

def row503 : Row := ⟨979940075169489759961041543682873948208186751107871069397152262331777826523264710428912098603470059520000000, 7409173933824, [17, 11, 7, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row503_valid : row503.Valid := Row.valid_of_cached row503 (by decide +kernel)

def row504 : Row := ⟨1371916105237285663945458161156023527491461451551019497156013167264488957132570594600476938044858083328000000, 7620436311552, [17, 11, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row504_valid : row504.Valid := Row.valid_of_cached row504 (by decide +kernel)

def row505 : Row := ⟨2286526842062142773242430268593372545819102419251699161926688612107481595220950991000794896741430138880000000, 8082153211392, [17, 10, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row505_valid : row505.Valid := Row.valid_of_cached row505 (by decide +kernel)

def row506 : Row := ⟨3429790263093214159863645402890058818728653628877548742890032918161222392831426486501192345112145208320000000, 8367378135552, [16, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row506_valid : row506.Valid := Row.valid_of_cached row506 (by decide +kernel)

def row507 : Row := ⟨6859580526186428319727290805780117637457307257755097485780065836322444785662852973002384690224290416640000000, 8890370122752, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row507_valid : row507.Valid := Row.valid_of_cached row507 (by decide +kernel)

def row508 : Row := ⟨13719161052372856639454581611560235274914614515510194971560131672644889571325705946004769380448580833280000000, 9413218785600, [18, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row508_valid : row508.Valid := Row.valid_of_cached row508 (by decide +kernel)

def row509 : Row := ⟨20578741578559284959181872417340352912371921773265292457340197508967334356988558919007154070672871249920000000, 9698372047872, [17, 12, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row509_valid : row509.Valid := Row.valid_of_cached row509 (by decide +kernel)

def row510 : Row := ⟨34297902630932141598636454028900588187286536288775487428900329181612223928314264865011923451121452083200000000, 10159981455360, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row510_valid : row510.Valid := Row.valid_of_cached row510 (by decide +kernel)

def row511 : Row := ⟨48017063683304998238091035640460823462201150804285682400460460854257113499639970811016692831570032916480000000, 10371888790272, [17, 11, 7, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row511_valid : row511.Valid := Row.valid_of_cached row511 (by decide +kernel)

def row512 : Row := ⟨75455385788050711517000198863581294012030379835306072343580724199546892642291382703026231592467194583040000000, 10667635151616, [17, 11, 7, 6, 6, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row512_valid : row512.Valid := Row.valid_of_cached row512 (by decide +kernel)

def row513 : Row := ⟨116612868945169281435363943698261999836774223381836657258261119217481561356268500541040539733812937082880000000, 11112223450752, [17, 11, 7, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row513_valid : row513.Valid := Row.valid_of_cached row513 (by decide +kernel)

def row514 : Row := ⟨212646996311779277911546014979183646761176524990408022059182040925995788355548442163073925396953002915840000000, 11851488488448, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row514_valid : row514.Valid := Row.valid_of_cached row514 (by decide +kernel)

def row515 : Row := ⟨1063234981558896389557730074895918233805882624952040110295910204629978941777742210815369626984765014579200000000, 13543895961600, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row515_valid : row515.Valid := Row.valid_of_cached row515 (by decide +kernel)

def row516 : Row := ⟨42810642063929499143418021918873714175371054595649563408753390884488377907321865404507882851689796490250240000000, 17793480420864, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row516_valid : row516.Valid := Row.valid_of_cached row516 (by decide +kernel)

def row517 : Row := ⟨116622093898290704563104266606587014477734941829528121010052340685330408782014736791590439492534273197578240000000, 20016193700736, [17, 11, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row517_valid : row517.Valid := Row.valid_of_cached row517 (by decide +kernel)

def row518 : Row := ⟨260156978696186956333078748583924878450331793312024269945501375374967834975263643612009441944884147902289920000000, 21348870418944, [17, 11, 7, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row518_valid : row518.Valid := Row.valid_of_cached row518 (by decide +kernel)

def row519 : Row := ⟨483148674721490061761431961655860488550616187579473644184502554267797407811203909565160392183356274675681280000000, 22238681388288, [17, 11, 7, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row519_valid : row519.Valid := Row.valid_of_cached row519 (by decide +kernel)

def row520 : Row := ⟨676408144610086086466004746318204683970862662611263101858303575974916370935685473391224549056698784545953792000000, 22873215665664, [17, 11, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row520_valid : row520.Valid := Row.valid_of_cached row520 (by decide +kernel)

def row521 : Row := ⟨1127346907683476810776674577197007806618104437685438503097172626624860618226142455652040915094497974243256320000000, 24259215711744, [17, 10, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row521_valid : row521.Valid := Row.valid_of_cached row521 (by decide +kernel)

def row522 : Row := ⟨1691020361525215216165011865795511709927156656528157754645758939937290927339213683478061372641746961364884480000000, 25115368241664, [16, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row522_valid : row522.Valid := Row.valid_of_cached row522 (by decide +kernel)

def row523 : Row := ⟨3382040723050430432330023731591023419854313313056315509291517879874581854678427366956122745283493922729768960000000, 26685140465664, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row523_valid : row523.Valid := Row.valid_of_cached row523 (by decide +kernel)

def row524 : Row := ⟨6635649519909072367229793397425425697182513462325682328356775587095698575634889137698721842011918455988787200000000, 27110087208960, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row524_valid : row524.Valid := Row.valid_of_cached row524 (by decide +kernel)

def row525 : Row := ⟨6764081446100860864660047463182046839708626626112631018583035759749163709356854733912245490566987845459537920000000, 28254626038080, [18, 11, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row525_valid : row525.Valid := Row.valid_of_cached row525 (by decide +kernel)

def row526 : Row := ⟨8064866339581795646325441206101671231960285592672752368310542636624002884233172951972292700291408584970987520000000, 28461545542656, [17, 11, 7, 6, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row526_valid : row526.Valid := Row.valid_of_cached row526 (by decide +kernel)

def row527 : Row := ⟨10146122169151291296990071194773070259562939939168946527874553639623745564035282100868368235850481768189306880000000, 29110635242496, [17, 12, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row527_valid : row527.Valid := Row.valid_of_cached row527 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row528 : Row := ⟨14977608916366191914604390811331675145069101814963682969719579182301719642147321196519972157684044514946119680000000, 29647855322112, [17, 11, 7, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row528_valid : row528.Valid := Row.valid_of_cached row528 (by decide +kernel)

def row529 : Row := ⟨16910203615252152161650118657955117099271566565281577546457589399372909273392136834780613726417469613648844800000000, 30496420300800, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row529_valid : row529.Valid := Row.valid_of_cached row529 (by decide +kernel)

def row530 : Row := ⟨23674285061353013026310166121137163938980193191394208565040625159122072982748991568692859216984457459108382720000000, 31132244507904, [17, 11, 7, 7, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row530_valid : row530.Valid := Row.valid_of_cached row530 (by decide +kernel)

def row531 : Row := ⟨34947754138187781134076911893107242005161237568248593596012351425370679165010416125213268367929437201540945920000000, 32341368923136, [17, 10, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row531_valid : row531.Valid := Row.valid_of_cached row531 (by decide +kernel)

def row532 : Row := ⟨40324331697908978231627206030508356159801427963363761841552713183120014421165864759861463501457042924854937600000000, 32526383493120, [17, 11, 8, 6, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row532_valid : row532.Valid := Row.valid_of_cached row532 (by decide +kernel)

def row533 : Row := ⟨52421631207281671701115367839660863007741856352372890394018527138056018747515624187819902551894155802311418880000000, 33482746377216, [16, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row533_valid : row533.Valid := Row.valid_of_cached row533 (by decide +kernel)

def row534 : Row := ⟨74888044581830959573021954056658375725345509074818414848597895911508598210736605982599860788420222574730598400000000, 33882224250880, [17, 11, 8, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row534_valid : row534.Valid := Row.valid_of_cached row534 (by decide +kernel)

def row535 : Row := ⟨104843262414563343402230735679321726015483712704745780788037054276112037495031248375639805103788311604622837760000000, 35575510588416, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row535_valid : row535.Valid := Row.valid_of_cached row535 (by decide +kernel)

def row536 : Row := ⟨174738770690938905670384559465536210025806187841242967980061757126853395825052080626066341839647186007704729600000000, 36960330854400, [17, 10, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row536_valid : row536.Valid := Row.valid_of_cached row536 (by decide +kernel)

def row537 : Row := ⟨209686524829126686804461471358643452030967425409491561576074108552224074990062496751279610207576623209245675520000000, 37667844823680, [18, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row537_valid : row537.Valid := Row.valid_of_cached row537 (by decide +kernel)

def row538 : Row := ⟨262108156036408358505576839198304315038709281761864451970092635690280093737578120939099512759470779011557094400000000, 38264728104960, [16, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row538_valid : row538.Valid := Row.valid_of_cached row538 (by decide +kernel)

def row539 : Row := ⟨314529787243690030206692207037965178046451138114237342364111162828336112485093745126919415311364934813868513280000000, 38809007290368, [17, 12, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row539_valid : row539.Valid := Row.valid_of_cached row539 (by decide +kernel)

def row540 : Row := ⟨524216312072816717011153678396608630077418563523728903940185271380560187475156241878199025518941558023114188800000000, 40656401756160, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row540_valid : row540.Valid := Row.valid_of_cached row540 (by decide +kernel)

def row541 : Row := ⟨733902836901943403815615149755252082108385988933220465516259379932784262465218738629478635726518181232359864320000000, 41504133298176, [17, 11, 7, 7, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row541_valid : row541.Valid := Row.valid_of_cached row541 (by decide +kernel)

def row542 : Row := ⟨1048432624145633434022307356793217260154837127047457807880370542761120374950312483756398051037883116046228377600000000, 43047537937920, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row542_valid : row542.Valid := Row.valid_of_cached row542 (by decide +kernel)

def row543 : Row := ⟨1572648936218450151033461035189825890232255690571186711820555814141680562425468725634597076556824674069342566400000000, 44351666454528, [17, 12, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row543_valid : row543.Valid := Row.valid_of_cached row543 (by decide +kernel)

def row544 : Row := ⟨1782335461047576837837922506548469342263223115980678273396629922693904637415531222385876686764401297278588241920000000, 44467170633216, [17, 11, 7, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row544_valid : row544.Valid := Row.valid_of_cached row544 (by decide +kernel)

def row545 : Row := ⟨2621081560364083585055768391983043150387092817618644519700926356902800937375781209390995127594707790115570944000000000, 45738260367360, [17, 11, 9, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row545_valid : row545.Valid := Row.valid_of_cached row545 (by decide +kernel)

def row546 : Row := ⟨3669514184509717019078075748776260410541929944666102327581296899663921312326093693147393178632590906161799321600000000, 47431788564480, [17, 11, 8, 7, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row546_valid : row546.Valid := Row.valid_of_cached row546 (by decide +kernel)

def row547 : Row := ⟨5766379432800983887122690462362694930851604198761017943342037985186162062226718660660189280708357138254256076800000000, 48784807618560, [17, 11, 8, 6, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row547_valid : row547.Valid := Row.valid_of_cached row547 (by decide +kernel)

def row548 : Row := ⟨8911677305237884189189612532742346711316115579903391366983149613469523187077656111929383433822006486392941209600000000, 50817995612160, [17, 11, 8, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row548_valid : row548.Valid := Row.valid_of_cached row548 (by decide +kernel)

def row549 : Row := ⟨19396003546694218529412686100674519312864486850377969445786855041080726936580780949493363944200837646855224985600000000, 54200297717760, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row549_valid : row549.Valid := Row.valid_of_cached row549 (by decide +kernel)

def row550 : Row := ⟨722265234773926872697967538094847370520667296822993683848787266908135826303270270059782617359997678644246729328640000000, 71189241725952, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row550_valid : row550.Valid := Row.valid_of_cached row550 (by decide +kernel)

def row551 : Row := ⟨3611326173869634363489837690474236852603336484114968419243936334540679131516351350298913086799988393221233646643200000000, 81357394145280, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row551_valid : row551.Valid := Row.valid_of_cached row551 (by decide +kernel)

def row552 : Row := ⟨7222652347739268726979675380948473705206672968229936838487872669081358263032702700597826173599976786442467293286400000000, 86142453419520, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row552_valid : row552.Valid := Row.valid_of_cached row552 (by decide +kernel)

def row553 : Row := ⟨9669034594554182328053436397076182540841191231662657380556345669899237674705069744348702780787065697979432021657600000000, 91522212833280, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row553_valid : row553.Valid := Row.valid_of_cached row553 (by decide +kernel)

def row554 : Row := ⟨19338069189108364656106872794152365081682382463325314761112691339798475349410139488697405561574131395958864043315200000000, 96905316591360, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row554_valid : row554.Valid := Row.valid_of_cached row554 (by decide +kernel)

def row555 : Row := ⟨23056928648552280936127425254566281443544379090887875292095901212836643685835166313446906631107618202874030205491200000000, 97617430671360, [17, 11, 8, 6, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row555_valid : row555.Valid := Row.valid_of_cached row555 (by decide +kernel)

def row556 : Row := ⟨42820010347311378881379504044194522680868132597363196971035245109553766845122451724972826600628433805337484667340800000000, 101685973196800, [17, 11, 8, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row556_valid : row556.Valid := Row.valid_of_cached row556 (by decide +kernel)

def row557 : Row := ⟨46113857297104561872254850509132562887088758181775750584191802425673287371670332626893813262215236405748060410982400000000, 103358880714240, [18, 11, 8, 6, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row557_valid : row557.Valid := Row.valid_of_cached row557 (by decide +kernel)

def row558 : Row := ⟨59948014486235930433931305661872331753215385636308475759449343153375273583171432414961957240879807327472478534277120000000, 106768622103552, [17, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row558_valid : row558.Valid := Row.valid_of_cached row558 (by decide +kernel)

def row559 : Row := ⟨85640020694622757762759008088389045361736265194726393942070490219107533690244903449945653201256867610674969334681600000000, 107666859340800, [18, 11, 8, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row559_valid : row559.Valid := Row.valid_of_cached row559 (by decide +kernel)

def row560 : Row := ⟨99913357477059884056552176103120552922025642727180792932415571922292122638619054024936595401466345545787464223795200000000, 110925961359360, [17, 10, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row560_valid : row560.Valid := Row.valid_of_cached row560 (by decide +kernel)

def row561 : Row := ⟨119896028972471860867862611323744663506430771272616951518898686306750547166342864829923914481759614654944957068554240000000, 113048443566720, [18, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row561_valid : row561.Valid := Row.valid_of_cached row561 (by decide +kernel)

def row562 : Row := ⟨149870036215589826084828264154680829383038464090771189398623357883438183957928581037404893102199518318681196335692800000000, 114840825262080, [16, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row562_valid : row562.Valid := Row.valid_of_cached row562 (by decide +kernel)

def row563 : Row := ⟨199826714954119768113104352206241105844051285454361585864831143844584245277238108049873190802932691091574928447590400000000, 117450216967680, [18, 10, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row563_valid : row563.Valid := Row.valid_of_cached row563 (by decide +kernel)

def row564 : Row := ⟨299740072431179652169656528309361658766076928181542378797246715766876367915857162074809786204399036637362392671385600000000, 122018633134080, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row564_valid : row564.Valid := Row.valid_of_cached row564 (by decide +kernel)

def row565 : Row := ⟨599480144862359304339313056618723317532153856363084757594493431533752735831714324149619572408798073274724785342771200000000, 129195366059520, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row565_valid : row565.Valid := Row.valid_of_cached row565 (by decide +kernel)

def row566 : Row := ⟨899220217293538956508969584928084976298230784544627136391740147300629103747571486224429358613197109912087178014156800000000, 133109692489728, [17, 12, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row566_valid : row566.Valid := Row.valid_of_cached row566 (by decide +kernel)

def row567 : Row := ⟨1198960289724718608678626113237446635064307712726169515188986863067505471663428648299239144817596146549449570685542400000000, 136373173931520, [19, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row567_valid : row567.Valid := Row.valid_of_cached row567 (by decide +kernel)

def row568 : Row := ⟨1498700362155898260848282641546808293830384640907711893986233578834381839579285810374048931021995183186811963356928000000000, 137270579066880, [17, 11, 9, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row568_valid : row568.Valid := Row.valid_of_cached row568 (by decide +kernel)

def row569 : Row := ⟨1798440434587077913017939169856169952596461569089254272783480294601258207495142972448858717226394219824174356028313600000000, 140938723574784, [18, 12, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row569_valid : row569.Valid := Row.valid_of_cached row569 (by decide +kernel)

def row570 : Row := ⟨2098180507018257565187595698165531611362538497270796651580727010368134575411000134523668503430793256461536748699699200000000, 142353711697920, [17, 11, 8, 7, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row570_valid : row570.Valid := Row.valid_of_cached row570 (by decide +kernel)

def row571 : Row := ⟨2997400724311796521696565283093616587660769281815423787972467157668763679158571620748097862043990366373623926713856000000000, 145344438443520, [18, 11, 9, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row571_valid : row571.Valid := Row.valid_of_cached row571 (by decide +kernel)

def row572 : Row := ⟨3297140796742976173866221811402978246426846209996966166769713873435640047074428782822907648248389403010986319385241600000000, 146416610764800, [17, 11, 8, 6, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row572_valid : row572.Valid := Row.valid_of_cached row572 (by decide +kernel)

def row573 : Row := ⟨4196361014036515130375191396331063222725076994541593303161454020736269150822000269047337006861586512923073497399398400000000, 150726560140800, [18, 11, 8, 7, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row573_valid : row573.Valid := Row.valid_of_cached row573 (by decide +kernel)

def row574 : Row := ⟨6594281593485952347732443622805956492853692419993932333539427746871280094148857565645815296496778806021972638770483200000000, 155028268258560, [18, 11, 8, 6, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row574_valid : row574.Valid := Row.valid_of_cached row574 (by decide +kernel)

def row575 : Row := ⟨11090382679953647130277291547446381374344846342717068015498128483374425612886714996767962089562764355582408528841267200000000, 162675034890240, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row575_valid : row575.Valid := Row.valid_of_cached row575 (by decide +kernel)

end A379773.FiniteBank

namespace A379773.FiniteBank

def row576 : Row := ⟨22180765359907294260554583094892762748689692685434136030996256966748851225773429993535924179125528711164817057682534400000000, 172242903997440, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row576_valid : row576.Valid := Row.valid_of_cached row576 (by decide +kernel)

def row577 : Row := ⟨2374241113727374024835849360738453699086095348125997182452991235589427710261504580794568316525044769204547512350045337600000000, 244126447595520, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row577_valid : row577.Valid := Row.valid_of_cached row577 (by decide +kernel)

def row578 : Row := ⟨4748482227454748049671698721476907398172190696251994364905982471178855420523009161589136633050089538409095024700090675200000000, 258485487275520, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row578_valid : row578.Valid := Row.valid_of_cached row578 (by decide +kernel)

def row579 : Row := ⟨13632739298176534723251006006820798659268547482787983821826852901126391368598316625207521301337353836077724425751873228800000000, 290786286216960, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row579_valid : row579.Valid := Row.valid_of_cached row579 (by decide +kernel)

def row580 : Row := ⟨32508839864882505878521629708572673725948074766648269113587110764224471725119062721648704641650612993723804399869851545600000000, 310158457966080, [18, 11, 8, 6, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row580_valid : row580.Valid := Row.valid_of_cached row580 (by decide +kernel)

def row581 : Row := ⟨60373559749067510917254455173063536919617853138061071210947491419274018918078259340204737191636852702629922456901152870400000000, 323084444267520, [18, 11, 8, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row581_valid : row581.Valid := Row.valid_of_cached row581 (by decide +kernel)

def row582 : Row := ⟨84522983648694515284156237242288951687464994393285499695326487986983626485309563076286632068291593783681891439661614018560000000, 339235148995200, [18, 11, 7, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row582_valid : row582.Valid := Row.valid_of_cached row582 (by decide +kernel)

def row583 : Row := ⟨140871639414490858806927062070481586145774990655475832825544146644972710808849271793811053447152656306136485732769356697600000000, 352446680010240, [18, 10, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row583_valid : row583.Valid := Row.valid_of_cached row583 (by decide +kernel)

def row584 : Row := ⟨211307459121736288210390593105722379218662485983213749238316219967459066213273907690716580170728984459204728599154035046400000000, 366154755256320, [17, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row584_valid : row584.Valid := Row.valid_of_cached row584 (by decide +kernel)

def row585 : Row := ⟨422614918243472576420781186211444758437324971966427498476632439934918132426547815381433160341457968918409457198308070092800000000, 387691602808320, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row585_valid : row585.Valid := Row.valid_of_cached row585 (by decide +kernel)

def row586 : Row := ⟨845229836486945152841562372422889516874649943932854996953264879869836264853095630762866320682915937836818914396616140185600000000, 409230600261120, [19, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row586_valid : row586.Valid := Row.valid_of_cached row586 (by decide +kernel)

def row587 : Row := ⟨1267844754730417729262343558634334275311974915899282495429897319804754397279643446144299481024373906755228371594924210278400000000, 422932942439424, [18, 12, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row587_valid : row587.Valid := Row.valid_of_cached row587 (by decide +kernel)

def row588 : Row := ⟨2113074591217362882103905931057223792186624859832137492383162199674590662132739076907165801707289844592047285991540350464000000000, 436152356421120, [18, 11, 9, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row588_valid : row588.Valid := Row.valid_of_cached row588 (by decide +kernel)

def row589 : Row := ⟨2958304427704308034945468303480113309061274803764992489336427079544426926985834707670032122390205782428866200388156490649600000000, 452304136097280, [18, 11, 8, 7, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row589_valid : row589.Valid := Row.valid_of_cached row589 (by decide +kernel)

def row590 : Row := ⟨4648764100678198340628593048325892342810574691630702483242956839284099456692025969195764763756037658102504029181388771020800000000, 465217581323520, [18, 11, 8, 6, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row590_valid : row590.Valid := Row.valid_of_cached row590 (by decide +kernel)

def row591 : Row := ⟨7184453610139033799153280165594560893434524523429267474102751478893608251251312861484363725804785471612960772371237191577600000000, 484604085726720, [18, 11, 8, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row591_valid : row591.Valid := Row.valid_of_cached row591 (by decide +kernel)

def row592 : Row := ⟨15636751975008485327568903889823456062181023962757817443635400277591970899782269169113026932633944849981149916337398593433600000000, 516886968867840, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row592_valid : row592.Valid := Row.valid_of_cached row592 (by decide +kernel)

def row593 : Row := ⟨3976383765752833471543130181063483732136790661232116333166634627347644708001388394923904605652778029553314582778880631503155200000000, 775572715998720, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]⟩
theorem row593_valid : row593.Valid := Row.valid_of_cached row593 (by decide +kernel)

def row594 : Row := ⟨71356206676434596646841471099184215573194708415810327598675258387753484285084914746909468148439101740334230187967012932324120064000000000, 1744847508003840, [18, 11, 9, 6, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row594_valid : row594.Valid := Row.valid_of_cached row594 (by decide +kernel)

def row595 : Row := ⟨585120894746763692504100063013310567700196609009644686309137118779578571137696300924657638817200634270740687541329506045057784524800000000, 2067864389498880, [18, 11, 8, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩
theorem row595_valid : row595.Valid := Row.valid_of_cached row595 (by decide +kernel)

end A379773.FiniteBank

/-! Exact cached witness values and scores. All row claims are checked by the Lean kernel. -/
namespace A379773.FiniteBank

def tree0 : Tree := .node row0 Tree.empty Tree.empty
theorem tree0_valid : tree0.Valid := ⟨row0_valid, True.intro, True.intro⟩

def tree1 : Tree := .node row1 tree0 Tree.empty
theorem tree1_valid : tree1.Valid := ⟨row1_valid, tree0_valid, True.intro⟩

def tree3 : Tree := .node row3 Tree.empty Tree.empty
theorem tree3_valid : tree3.Valid := ⟨row3_valid, True.intro, True.intro⟩

def tree2 : Tree := .node row2 tree1 tree3
theorem tree2_valid : tree2.Valid := ⟨row2_valid, tree1_valid, tree3_valid⟩

def tree5 : Tree := .node row5 Tree.empty Tree.empty
theorem tree5_valid : tree5.Valid := ⟨row5_valid, True.intro, True.intro⟩

def tree6 : Tree := .node row6 tree5 Tree.empty
theorem tree6_valid : tree6.Valid := ⟨row6_valid, tree5_valid, True.intro⟩

def tree8 : Tree := .node row8 Tree.empty Tree.empty
theorem tree8_valid : tree8.Valid := ⟨row8_valid, True.intro, True.intro⟩

def tree7 : Tree := .node row7 tree6 tree8
theorem tree7_valid : tree7.Valid := ⟨row7_valid, tree6_valid, tree8_valid⟩

def tree4 : Tree := .node row4 tree2 tree7
theorem tree4_valid : tree4.Valid := ⟨row4_valid, tree2_valid, tree7_valid⟩

def tree10 : Tree := .node row10 Tree.empty Tree.empty
theorem tree10_valid : tree10.Valid := ⟨row10_valid, True.intro, True.intro⟩

def tree11 : Tree := .node row11 tree10 Tree.empty
theorem tree11_valid : tree11.Valid := ⟨row11_valid, tree10_valid, True.intro⟩

def tree13 : Tree := .node row13 Tree.empty Tree.empty
theorem tree13_valid : tree13.Valid := ⟨row13_valid, True.intro, True.intro⟩

def tree12 : Tree := .node row12 tree11 tree13
theorem tree12_valid : tree12.Valid := ⟨row12_valid, tree11_valid, tree13_valid⟩

def tree15 : Tree := .node row15 Tree.empty Tree.empty
theorem tree15_valid : tree15.Valid := ⟨row15_valid, True.intro, True.intro⟩

def tree17 : Tree := .node row17 Tree.empty Tree.empty
theorem tree17_valid : tree17.Valid := ⟨row17_valid, True.intro, True.intro⟩

def tree16 : Tree := .node row16 tree15 tree17
theorem tree16_valid : tree16.Valid := ⟨row16_valid, tree15_valid, tree17_valid⟩

def tree14 : Tree := .node row14 tree12 tree16
theorem tree14_valid : tree14.Valid := ⟨row14_valid, tree12_valid, tree16_valid⟩

def tree9 : Tree := .node row9 tree4 tree14
theorem tree9_valid : tree9.Valid := ⟨row9_valid, tree4_valid, tree14_valid⟩

def tree19 : Tree := .node row19 Tree.empty Tree.empty
theorem tree19_valid : tree19.Valid := ⟨row19_valid, True.intro, True.intro⟩

def tree20 : Tree := .node row20 tree19 Tree.empty
theorem tree20_valid : tree20.Valid := ⟨row20_valid, tree19_valid, True.intro⟩

def tree22 : Tree := .node row22 Tree.empty Tree.empty
theorem tree22_valid : tree22.Valid := ⟨row22_valid, True.intro, True.intro⟩

def tree21 : Tree := .node row21 tree20 tree22
theorem tree21_valid : tree21.Valid := ⟨row21_valid, tree20_valid, tree22_valid⟩

def tree24 : Tree := .node row24 Tree.empty Tree.empty
theorem tree24_valid : tree24.Valid := ⟨row24_valid, True.intro, True.intro⟩

def tree25 : Tree := .node row25 tree24 Tree.empty
theorem tree25_valid : tree25.Valid := ⟨row25_valid, tree24_valid, True.intro⟩

def tree27 : Tree := .node row27 Tree.empty Tree.empty
theorem tree27_valid : tree27.Valid := ⟨row27_valid, True.intro, True.intro⟩

def tree26 : Tree := .node row26 tree25 tree27
theorem tree26_valid : tree26.Valid := ⟨row26_valid, tree25_valid, tree27_valid⟩

def tree23 : Tree := .node row23 tree21 tree26
theorem tree23_valid : tree23.Valid := ⟨row23_valid, tree21_valid, tree26_valid⟩

def tree29 : Tree := .node row29 Tree.empty Tree.empty
theorem tree29_valid : tree29.Valid := ⟨row29_valid, True.intro, True.intro⟩

def tree30 : Tree := .node row30 tree29 Tree.empty
theorem tree30_valid : tree30.Valid := ⟨row30_valid, tree29_valid, True.intro⟩

def tree32 : Tree := .node row32 Tree.empty Tree.empty
theorem tree32_valid : tree32.Valid := ⟨row32_valid, True.intro, True.intro⟩

def tree31 : Tree := .node row31 tree30 tree32
theorem tree31_valid : tree31.Valid := ⟨row31_valid, tree30_valid, tree32_valid⟩

def tree34 : Tree := .node row34 Tree.empty Tree.empty
theorem tree34_valid : tree34.Valid := ⟨row34_valid, True.intro, True.intro⟩

def tree36 : Tree := .node row36 Tree.empty Tree.empty
theorem tree36_valid : tree36.Valid := ⟨row36_valid, True.intro, True.intro⟩

def tree35 : Tree := .node row35 tree34 tree36
theorem tree35_valid : tree35.Valid := ⟨row35_valid, tree34_valid, tree36_valid⟩

def tree33 : Tree := .node row33 tree31 tree35
theorem tree33_valid : tree33.Valid := ⟨row33_valid, tree31_valid, tree35_valid⟩

def tree28 : Tree := .node row28 tree23 tree33
theorem tree28_valid : tree28.Valid := ⟨row28_valid, tree23_valid, tree33_valid⟩

def tree18 : Tree := .node row18 tree9 tree28
theorem tree18_valid : tree18.Valid := ⟨row18_valid, tree9_valid, tree28_valid⟩

def tree38 : Tree := .node row38 Tree.empty Tree.empty
theorem tree38_valid : tree38.Valid := ⟨row38_valid, True.intro, True.intro⟩

def tree39 : Tree := .node row39 tree38 Tree.empty
theorem tree39_valid : tree39.Valid := ⟨row39_valid, tree38_valid, True.intro⟩

def tree41 : Tree := .node row41 Tree.empty Tree.empty
theorem tree41_valid : tree41.Valid := ⟨row41_valid, True.intro, True.intro⟩

def tree40 : Tree := .node row40 tree39 tree41
theorem tree40_valid : tree40.Valid := ⟨row40_valid, tree39_valid, tree41_valid⟩

def tree43 : Tree := .node row43 Tree.empty Tree.empty
theorem tree43_valid : tree43.Valid := ⟨row43_valid, True.intro, True.intro⟩

def tree44 : Tree := .node row44 tree43 Tree.empty
theorem tree44_valid : tree44.Valid := ⟨row44_valid, tree43_valid, True.intro⟩

def tree46 : Tree := .node row46 Tree.empty Tree.empty
theorem tree46_valid : tree46.Valid := ⟨row46_valid, True.intro, True.intro⟩

def tree45 : Tree := .node row45 tree44 tree46
theorem tree45_valid : tree45.Valid := ⟨row45_valid, tree44_valid, tree46_valid⟩

def tree42 : Tree := .node row42 tree40 tree45
theorem tree42_valid : tree42.Valid := ⟨row42_valid, tree40_valid, tree45_valid⟩

def tree48 : Tree := .node row48 Tree.empty Tree.empty
theorem tree48_valid : tree48.Valid := ⟨row48_valid, True.intro, True.intro⟩

def tree49 : Tree := .node row49 tree48 Tree.empty
theorem tree49_valid : tree49.Valid := ⟨row49_valid, tree48_valid, True.intro⟩

def tree51 : Tree := .node row51 Tree.empty Tree.empty
theorem tree51_valid : tree51.Valid := ⟨row51_valid, True.intro, True.intro⟩

def tree50 : Tree := .node row50 tree49 tree51
theorem tree50_valid : tree50.Valid := ⟨row50_valid, tree49_valid, tree51_valid⟩

def tree53 : Tree := .node row53 Tree.empty Tree.empty
theorem tree53_valid : tree53.Valid := ⟨row53_valid, True.intro, True.intro⟩

def tree55 : Tree := .node row55 Tree.empty Tree.empty
theorem tree55_valid : tree55.Valid := ⟨row55_valid, True.intro, True.intro⟩

def tree54 : Tree := .node row54 tree53 tree55
theorem tree54_valid : tree54.Valid := ⟨row54_valid, tree53_valid, tree55_valid⟩

def tree52 : Tree := .node row52 tree50 tree54
theorem tree52_valid : tree52.Valid := ⟨row52_valid, tree50_valid, tree54_valid⟩

def tree47 : Tree := .node row47 tree42 tree52
theorem tree47_valid : tree47.Valid := ⟨row47_valid, tree42_valid, tree52_valid⟩

def tree57 : Tree := .node row57 Tree.empty Tree.empty
theorem tree57_valid : tree57.Valid := ⟨row57_valid, True.intro, True.intro⟩

def tree58 : Tree := .node row58 tree57 Tree.empty
theorem tree58_valid : tree58.Valid := ⟨row58_valid, tree57_valid, True.intro⟩

def tree60 : Tree := .node row60 Tree.empty Tree.empty
theorem tree60_valid : tree60.Valid := ⟨row60_valid, True.intro, True.intro⟩

def tree59 : Tree := .node row59 tree58 tree60
theorem tree59_valid : tree59.Valid := ⟨row59_valid, tree58_valid, tree60_valid⟩

def tree62 : Tree := .node row62 Tree.empty Tree.empty
theorem tree62_valid : tree62.Valid := ⟨row62_valid, True.intro, True.intro⟩

def tree64 : Tree := .node row64 Tree.empty Tree.empty
theorem tree64_valid : tree64.Valid := ⟨row64_valid, True.intro, True.intro⟩

def tree63 : Tree := .node row63 tree62 tree64
theorem tree63_valid : tree63.Valid := ⟨row63_valid, tree62_valid, tree64_valid⟩

def tree61 : Tree := .node row61 tree59 tree63
theorem tree61_valid : tree61.Valid := ⟨row61_valid, tree59_valid, tree63_valid⟩

def tree66 : Tree := .node row66 Tree.empty Tree.empty
theorem tree66_valid : tree66.Valid := ⟨row66_valid, True.intro, True.intro⟩

def tree67 : Tree := .node row67 tree66 Tree.empty
theorem tree67_valid : tree67.Valid := ⟨row67_valid, tree66_valid, True.intro⟩

def tree69 : Tree := .node row69 Tree.empty Tree.empty
theorem tree69_valid : tree69.Valid := ⟨row69_valid, True.intro, True.intro⟩

def tree68 : Tree := .node row68 tree67 tree69
theorem tree68_valid : tree68.Valid := ⟨row68_valid, tree67_valid, tree69_valid⟩

def tree71 : Tree := .node row71 Tree.empty Tree.empty
theorem tree71_valid : tree71.Valid := ⟨row71_valid, True.intro, True.intro⟩

def tree73 : Tree := .node row73 Tree.empty Tree.empty
theorem tree73_valid : tree73.Valid := ⟨row73_valid, True.intro, True.intro⟩

def tree72 : Tree := .node row72 tree71 tree73
theorem tree72_valid : tree72.Valid := ⟨row72_valid, tree71_valid, tree73_valid⟩

def tree70 : Tree := .node row70 tree68 tree72
theorem tree70_valid : tree70.Valid := ⟨row70_valid, tree68_valid, tree72_valid⟩

def tree65 : Tree := .node row65 tree61 tree70
theorem tree65_valid : tree65.Valid := ⟨row65_valid, tree61_valid, tree70_valid⟩

def tree56 : Tree := .node row56 tree47 tree65
theorem tree56_valid : tree56.Valid := ⟨row56_valid, tree47_valid, tree65_valid⟩

def tree37 : Tree := .node row37 tree18 tree56
theorem tree37_valid : tree37.Valid := ⟨row37_valid, tree18_valid, tree56_valid⟩

def tree75 : Tree := .node row75 Tree.empty Tree.empty
theorem tree75_valid : tree75.Valid := ⟨row75_valid, True.intro, True.intro⟩

def tree76 : Tree := .node row76 tree75 Tree.empty
theorem tree76_valid : tree76.Valid := ⟨row76_valid, tree75_valid, True.intro⟩

def tree78 : Tree := .node row78 Tree.empty Tree.empty
theorem tree78_valid : tree78.Valid := ⟨row78_valid, True.intro, True.intro⟩

def tree77 : Tree := .node row77 tree76 tree78
theorem tree77_valid : tree77.Valid := ⟨row77_valid, tree76_valid, tree78_valid⟩

def tree80 : Tree := .node row80 Tree.empty Tree.empty
theorem tree80_valid : tree80.Valid := ⟨row80_valid, True.intro, True.intro⟩

def tree81 : Tree := .node row81 tree80 Tree.empty
theorem tree81_valid : tree81.Valid := ⟨row81_valid, tree80_valid, True.intro⟩

def tree83 : Tree := .node row83 Tree.empty Tree.empty
theorem tree83_valid : tree83.Valid := ⟨row83_valid, True.intro, True.intro⟩

def tree82 : Tree := .node row82 tree81 tree83
theorem tree82_valid : tree82.Valid := ⟨row82_valid, tree81_valid, tree83_valid⟩

def tree79 : Tree := .node row79 tree77 tree82
theorem tree79_valid : tree79.Valid := ⟨row79_valid, tree77_valid, tree82_valid⟩

def tree85 : Tree := .node row85 Tree.empty Tree.empty
theorem tree85_valid : tree85.Valid := ⟨row85_valid, True.intro, True.intro⟩

def tree86 : Tree := .node row86 tree85 Tree.empty
theorem tree86_valid : tree86.Valid := ⟨row86_valid, tree85_valid, True.intro⟩

def tree88 : Tree := .node row88 Tree.empty Tree.empty
theorem tree88_valid : tree88.Valid := ⟨row88_valid, True.intro, True.intro⟩

def tree87 : Tree := .node row87 tree86 tree88
theorem tree87_valid : tree87.Valid := ⟨row87_valid, tree86_valid, tree88_valid⟩

def tree90 : Tree := .node row90 Tree.empty Tree.empty
theorem tree90_valid : tree90.Valid := ⟨row90_valid, True.intro, True.intro⟩

def tree92 : Tree := .node row92 Tree.empty Tree.empty
theorem tree92_valid : tree92.Valid := ⟨row92_valid, True.intro, True.intro⟩

def tree91 : Tree := .node row91 tree90 tree92
theorem tree91_valid : tree91.Valid := ⟨row91_valid, tree90_valid, tree92_valid⟩

def tree89 : Tree := .node row89 tree87 tree91
theorem tree89_valid : tree89.Valid := ⟨row89_valid, tree87_valid, tree91_valid⟩

def tree84 : Tree := .node row84 tree79 tree89
theorem tree84_valid : tree84.Valid := ⟨row84_valid, tree79_valid, tree89_valid⟩

def tree94 : Tree := .node row94 Tree.empty Tree.empty
theorem tree94_valid : tree94.Valid := ⟨row94_valid, True.intro, True.intro⟩

def tree95 : Tree := .node row95 tree94 Tree.empty
theorem tree95_valid : tree95.Valid := ⟨row95_valid, tree94_valid, True.intro⟩

def tree97 : Tree := .node row97 Tree.empty Tree.empty
theorem tree97_valid : tree97.Valid := ⟨row97_valid, True.intro, True.intro⟩

def tree96 : Tree := .node row96 tree95 tree97
theorem tree96_valid : tree96.Valid := ⟨row96_valid, tree95_valid, tree97_valid⟩

def tree99 : Tree := .node row99 Tree.empty Tree.empty
theorem tree99_valid : tree99.Valid := ⟨row99_valid, True.intro, True.intro⟩

def tree100 : Tree := .node row100 tree99 Tree.empty
theorem tree100_valid : tree100.Valid := ⟨row100_valid, tree99_valid, True.intro⟩

def tree102 : Tree := .node row102 Tree.empty Tree.empty
theorem tree102_valid : tree102.Valid := ⟨row102_valid, True.intro, True.intro⟩

def tree101 : Tree := .node row101 tree100 tree102
theorem tree101_valid : tree101.Valid := ⟨row101_valid, tree100_valid, tree102_valid⟩

def tree98 : Tree := .node row98 tree96 tree101
theorem tree98_valid : tree98.Valid := ⟨row98_valid, tree96_valid, tree101_valid⟩

def tree104 : Tree := .node row104 Tree.empty Tree.empty
theorem tree104_valid : tree104.Valid := ⟨row104_valid, True.intro, True.intro⟩

def tree105 : Tree := .node row105 tree104 Tree.empty
theorem tree105_valid : tree105.Valid := ⟨row105_valid, tree104_valid, True.intro⟩

def tree107 : Tree := .node row107 Tree.empty Tree.empty
theorem tree107_valid : tree107.Valid := ⟨row107_valid, True.intro, True.intro⟩

def tree106 : Tree := .node row106 tree105 tree107
theorem tree106_valid : tree106.Valid := ⟨row106_valid, tree105_valid, tree107_valid⟩

def tree109 : Tree := .node row109 Tree.empty Tree.empty
theorem tree109_valid : tree109.Valid := ⟨row109_valid, True.intro, True.intro⟩

def tree111 : Tree := .node row111 Tree.empty Tree.empty
theorem tree111_valid : tree111.Valid := ⟨row111_valid, True.intro, True.intro⟩

def tree110 : Tree := .node row110 tree109 tree111
theorem tree110_valid : tree110.Valid := ⟨row110_valid, tree109_valid, tree111_valid⟩

def tree108 : Tree := .node row108 tree106 tree110
theorem tree108_valid : tree108.Valid := ⟨row108_valid, tree106_valid, tree110_valid⟩

def tree103 : Tree := .node row103 tree98 tree108
theorem tree103_valid : tree103.Valid := ⟨row103_valid, tree98_valid, tree108_valid⟩

def tree93 : Tree := .node row93 tree84 tree103
theorem tree93_valid : tree93.Valid := ⟨row93_valid, tree84_valid, tree103_valid⟩

def tree113 : Tree := .node row113 Tree.empty Tree.empty
theorem tree113_valid : tree113.Valid := ⟨row113_valid, True.intro, True.intro⟩

def tree114 : Tree := .node row114 tree113 Tree.empty
theorem tree114_valid : tree114.Valid := ⟨row114_valid, tree113_valid, True.intro⟩

def tree116 : Tree := .node row116 Tree.empty Tree.empty
theorem tree116_valid : tree116.Valid := ⟨row116_valid, True.intro, True.intro⟩

def tree115 : Tree := .node row115 tree114 tree116
theorem tree115_valid : tree115.Valid := ⟨row115_valid, tree114_valid, tree116_valid⟩

def tree118 : Tree := .node row118 Tree.empty Tree.empty
theorem tree118_valid : tree118.Valid := ⟨row118_valid, True.intro, True.intro⟩

def tree119 : Tree := .node row119 tree118 Tree.empty
theorem tree119_valid : tree119.Valid := ⟨row119_valid, tree118_valid, True.intro⟩

def tree121 : Tree := .node row121 Tree.empty Tree.empty
theorem tree121_valid : tree121.Valid := ⟨row121_valid, True.intro, True.intro⟩

def tree120 : Tree := .node row120 tree119 tree121
theorem tree120_valid : tree120.Valid := ⟨row120_valid, tree119_valid, tree121_valid⟩

def tree117 : Tree := .node row117 tree115 tree120
theorem tree117_valid : tree117.Valid := ⟨row117_valid, tree115_valid, tree120_valid⟩

def tree123 : Tree := .node row123 Tree.empty Tree.empty
theorem tree123_valid : tree123.Valid := ⟨row123_valid, True.intro, True.intro⟩

def tree124 : Tree := .node row124 tree123 Tree.empty
theorem tree124_valid : tree124.Valid := ⟨row124_valid, tree123_valid, True.intro⟩

def tree126 : Tree := .node row126 Tree.empty Tree.empty
theorem tree126_valid : tree126.Valid := ⟨row126_valid, True.intro, True.intro⟩

def tree125 : Tree := .node row125 tree124 tree126
theorem tree125_valid : tree125.Valid := ⟨row125_valid, tree124_valid, tree126_valid⟩

def tree128 : Tree := .node row128 Tree.empty Tree.empty
theorem tree128_valid : tree128.Valid := ⟨row128_valid, True.intro, True.intro⟩

def tree130 : Tree := .node row130 Tree.empty Tree.empty
theorem tree130_valid : tree130.Valid := ⟨row130_valid, True.intro, True.intro⟩

def tree129 : Tree := .node row129 tree128 tree130
theorem tree129_valid : tree129.Valid := ⟨row129_valid, tree128_valid, tree130_valid⟩

def tree127 : Tree := .node row127 tree125 tree129
theorem tree127_valid : tree127.Valid := ⟨row127_valid, tree125_valid, tree129_valid⟩

def tree122 : Tree := .node row122 tree117 tree127
theorem tree122_valid : tree122.Valid := ⟨row122_valid, tree117_valid, tree127_valid⟩

def tree132 : Tree := .node row132 Tree.empty Tree.empty
theorem tree132_valid : tree132.Valid := ⟨row132_valid, True.intro, True.intro⟩

def tree133 : Tree := .node row133 tree132 Tree.empty
theorem tree133_valid : tree133.Valid := ⟨row133_valid, tree132_valid, True.intro⟩

def tree135 : Tree := .node row135 Tree.empty Tree.empty
theorem tree135_valid : tree135.Valid := ⟨row135_valid, True.intro, True.intro⟩

def tree134 : Tree := .node row134 tree133 tree135
theorem tree134_valid : tree134.Valid := ⟨row134_valid, tree133_valid, tree135_valid⟩

def tree137 : Tree := .node row137 Tree.empty Tree.empty
theorem tree137_valid : tree137.Valid := ⟨row137_valid, True.intro, True.intro⟩

def tree139 : Tree := .node row139 Tree.empty Tree.empty
theorem tree139_valid : tree139.Valid := ⟨row139_valid, True.intro, True.intro⟩

def tree138 : Tree := .node row138 tree137 tree139
theorem tree138_valid : tree138.Valid := ⟨row138_valid, tree137_valid, tree139_valid⟩

def tree136 : Tree := .node row136 tree134 tree138
theorem tree136_valid : tree136.Valid := ⟨row136_valid, tree134_valid, tree138_valid⟩

def tree141 : Tree := .node row141 Tree.empty Tree.empty
theorem tree141_valid : tree141.Valid := ⟨row141_valid, True.intro, True.intro⟩

def tree142 : Tree := .node row142 tree141 Tree.empty
theorem tree142_valid : tree142.Valid := ⟨row142_valid, tree141_valid, True.intro⟩

def tree144 : Tree := .node row144 Tree.empty Tree.empty
theorem tree144_valid : tree144.Valid := ⟨row144_valid, True.intro, True.intro⟩

def tree143 : Tree := .node row143 tree142 tree144
theorem tree143_valid : tree143.Valid := ⟨row143_valid, tree142_valid, tree144_valid⟩

def tree146 : Tree := .node row146 Tree.empty Tree.empty
theorem tree146_valid : tree146.Valid := ⟨row146_valid, True.intro, True.intro⟩

def tree148 : Tree := .node row148 Tree.empty Tree.empty
theorem tree148_valid : tree148.Valid := ⟨row148_valid, True.intro, True.intro⟩

def tree147 : Tree := .node row147 tree146 tree148
theorem tree147_valid : tree147.Valid := ⟨row147_valid, tree146_valid, tree148_valid⟩

def tree145 : Tree := .node row145 tree143 tree147
theorem tree145_valid : tree145.Valid := ⟨row145_valid, tree143_valid, tree147_valid⟩

def tree140 : Tree := .node row140 tree136 tree145
theorem tree140_valid : tree140.Valid := ⟨row140_valid, tree136_valid, tree145_valid⟩

def tree131 : Tree := .node row131 tree122 tree140
theorem tree131_valid : tree131.Valid := ⟨row131_valid, tree122_valid, tree140_valid⟩

def tree112 : Tree := .node row112 tree93 tree131
theorem tree112_valid : tree112.Valid := ⟨row112_valid, tree93_valid, tree131_valid⟩

def tree74 : Tree := .node row74 tree37 tree112
theorem tree74_valid : tree74.Valid := ⟨row74_valid, tree37_valid, tree112_valid⟩

def tree150 : Tree := .node row150 Tree.empty Tree.empty
theorem tree150_valid : tree150.Valid := ⟨row150_valid, True.intro, True.intro⟩

def tree151 : Tree := .node row151 tree150 Tree.empty
theorem tree151_valid : tree151.Valid := ⟨row151_valid, tree150_valid, True.intro⟩

def tree153 : Tree := .node row153 Tree.empty Tree.empty
theorem tree153_valid : tree153.Valid := ⟨row153_valid, True.intro, True.intro⟩

def tree152 : Tree := .node row152 tree151 tree153
theorem tree152_valid : tree152.Valid := ⟨row152_valid, tree151_valid, tree153_valid⟩

def tree155 : Tree := .node row155 Tree.empty Tree.empty
theorem tree155_valid : tree155.Valid := ⟨row155_valid, True.intro, True.intro⟩

def tree156 : Tree := .node row156 tree155 Tree.empty
theorem tree156_valid : tree156.Valid := ⟨row156_valid, tree155_valid, True.intro⟩

def tree158 : Tree := .node row158 Tree.empty Tree.empty
theorem tree158_valid : tree158.Valid := ⟨row158_valid, True.intro, True.intro⟩

def tree157 : Tree := .node row157 tree156 tree158
theorem tree157_valid : tree157.Valid := ⟨row157_valid, tree156_valid, tree158_valid⟩

def tree154 : Tree := .node row154 tree152 tree157
theorem tree154_valid : tree154.Valid := ⟨row154_valid, tree152_valid, tree157_valid⟩

def tree160 : Tree := .node row160 Tree.empty Tree.empty
theorem tree160_valid : tree160.Valid := ⟨row160_valid, True.intro, True.intro⟩

def tree161 : Tree := .node row161 tree160 Tree.empty
theorem tree161_valid : tree161.Valid := ⟨row161_valid, tree160_valid, True.intro⟩

def tree163 : Tree := .node row163 Tree.empty Tree.empty
theorem tree163_valid : tree163.Valid := ⟨row163_valid, True.intro, True.intro⟩

def tree162 : Tree := .node row162 tree161 tree163
theorem tree162_valid : tree162.Valid := ⟨row162_valid, tree161_valid, tree163_valid⟩

def tree165 : Tree := .node row165 Tree.empty Tree.empty
theorem tree165_valid : tree165.Valid := ⟨row165_valid, True.intro, True.intro⟩

def tree167 : Tree := .node row167 Tree.empty Tree.empty
theorem tree167_valid : tree167.Valid := ⟨row167_valid, True.intro, True.intro⟩

def tree166 : Tree := .node row166 tree165 tree167
theorem tree166_valid : tree166.Valid := ⟨row166_valid, tree165_valid, tree167_valid⟩

def tree164 : Tree := .node row164 tree162 tree166
theorem tree164_valid : tree164.Valid := ⟨row164_valid, tree162_valid, tree166_valid⟩

def tree159 : Tree := .node row159 tree154 tree164
theorem tree159_valid : tree159.Valid := ⟨row159_valid, tree154_valid, tree164_valid⟩

def tree169 : Tree := .node row169 Tree.empty Tree.empty
theorem tree169_valid : tree169.Valid := ⟨row169_valid, True.intro, True.intro⟩

def tree170 : Tree := .node row170 tree169 Tree.empty
theorem tree170_valid : tree170.Valid := ⟨row170_valid, tree169_valid, True.intro⟩

def tree172 : Tree := .node row172 Tree.empty Tree.empty
theorem tree172_valid : tree172.Valid := ⟨row172_valid, True.intro, True.intro⟩

def tree171 : Tree := .node row171 tree170 tree172
theorem tree171_valid : tree171.Valid := ⟨row171_valid, tree170_valid, tree172_valid⟩

def tree174 : Tree := .node row174 Tree.empty Tree.empty
theorem tree174_valid : tree174.Valid := ⟨row174_valid, True.intro, True.intro⟩

def tree175 : Tree := .node row175 tree174 Tree.empty
theorem tree175_valid : tree175.Valid := ⟨row175_valid, tree174_valid, True.intro⟩

def tree177 : Tree := .node row177 Tree.empty Tree.empty
theorem tree177_valid : tree177.Valid := ⟨row177_valid, True.intro, True.intro⟩

def tree176 : Tree := .node row176 tree175 tree177
theorem tree176_valid : tree176.Valid := ⟨row176_valid, tree175_valid, tree177_valid⟩

def tree173 : Tree := .node row173 tree171 tree176
theorem tree173_valid : tree173.Valid := ⟨row173_valid, tree171_valid, tree176_valid⟩

def tree179 : Tree := .node row179 Tree.empty Tree.empty
theorem tree179_valid : tree179.Valid := ⟨row179_valid, True.intro, True.intro⟩

def tree180 : Tree := .node row180 tree179 Tree.empty
theorem tree180_valid : tree180.Valid := ⟨row180_valid, tree179_valid, True.intro⟩

def tree182 : Tree := .node row182 Tree.empty Tree.empty
theorem tree182_valid : tree182.Valid := ⟨row182_valid, True.intro, True.intro⟩

def tree181 : Tree := .node row181 tree180 tree182
theorem tree181_valid : tree181.Valid := ⟨row181_valid, tree180_valid, tree182_valid⟩

def tree184 : Tree := .node row184 Tree.empty Tree.empty
theorem tree184_valid : tree184.Valid := ⟨row184_valid, True.intro, True.intro⟩

def tree186 : Tree := .node row186 Tree.empty Tree.empty
theorem tree186_valid : tree186.Valid := ⟨row186_valid, True.intro, True.intro⟩

def tree185 : Tree := .node row185 tree184 tree186
theorem tree185_valid : tree185.Valid := ⟨row185_valid, tree184_valid, tree186_valid⟩

def tree183 : Tree := .node row183 tree181 tree185
theorem tree183_valid : tree183.Valid := ⟨row183_valid, tree181_valid, tree185_valid⟩

def tree178 : Tree := .node row178 tree173 tree183
theorem tree178_valid : tree178.Valid := ⟨row178_valid, tree173_valid, tree183_valid⟩

def tree168 : Tree := .node row168 tree159 tree178
theorem tree168_valid : tree168.Valid := ⟨row168_valid, tree159_valid, tree178_valid⟩

def tree188 : Tree := .node row188 Tree.empty Tree.empty
theorem tree188_valid : tree188.Valid := ⟨row188_valid, True.intro, True.intro⟩

def tree189 : Tree := .node row189 tree188 Tree.empty
theorem tree189_valid : tree189.Valid := ⟨row189_valid, tree188_valid, True.intro⟩

def tree191 : Tree := .node row191 Tree.empty Tree.empty
theorem tree191_valid : tree191.Valid := ⟨row191_valid, True.intro, True.intro⟩

def tree190 : Tree := .node row190 tree189 tree191
theorem tree190_valid : tree190.Valid := ⟨row190_valid, tree189_valid, tree191_valid⟩

def tree193 : Tree := .node row193 Tree.empty Tree.empty
theorem tree193_valid : tree193.Valid := ⟨row193_valid, True.intro, True.intro⟩

def tree194 : Tree := .node row194 tree193 Tree.empty
theorem tree194_valid : tree194.Valid := ⟨row194_valid, tree193_valid, True.intro⟩

def tree196 : Tree := .node row196 Tree.empty Tree.empty
theorem tree196_valid : tree196.Valid := ⟨row196_valid, True.intro, True.intro⟩

def tree195 : Tree := .node row195 tree194 tree196
theorem tree195_valid : tree195.Valid := ⟨row195_valid, tree194_valid, tree196_valid⟩

def tree192 : Tree := .node row192 tree190 tree195
theorem tree192_valid : tree192.Valid := ⟨row192_valid, tree190_valid, tree195_valid⟩

def tree198 : Tree := .node row198 Tree.empty Tree.empty
theorem tree198_valid : tree198.Valid := ⟨row198_valid, True.intro, True.intro⟩

def tree199 : Tree := .node row199 tree198 Tree.empty
theorem tree199_valid : tree199.Valid := ⟨row199_valid, tree198_valid, True.intro⟩

def tree201 : Tree := .node row201 Tree.empty Tree.empty
theorem tree201_valid : tree201.Valid := ⟨row201_valid, True.intro, True.intro⟩

def tree200 : Tree := .node row200 tree199 tree201
theorem tree200_valid : tree200.Valid := ⟨row200_valid, tree199_valid, tree201_valid⟩

def tree203 : Tree := .node row203 Tree.empty Tree.empty
theorem tree203_valid : tree203.Valid := ⟨row203_valid, True.intro, True.intro⟩

def tree205 : Tree := .node row205 Tree.empty Tree.empty
theorem tree205_valid : tree205.Valid := ⟨row205_valid, True.intro, True.intro⟩

def tree204 : Tree := .node row204 tree203 tree205
theorem tree204_valid : tree204.Valid := ⟨row204_valid, tree203_valid, tree205_valid⟩

def tree202 : Tree := .node row202 tree200 tree204
theorem tree202_valid : tree202.Valid := ⟨row202_valid, tree200_valid, tree204_valid⟩

def tree197 : Tree := .node row197 tree192 tree202
theorem tree197_valid : tree197.Valid := ⟨row197_valid, tree192_valid, tree202_valid⟩

def tree207 : Tree := .node row207 Tree.empty Tree.empty
theorem tree207_valid : tree207.Valid := ⟨row207_valid, True.intro, True.intro⟩

def tree208 : Tree := .node row208 tree207 Tree.empty
theorem tree208_valid : tree208.Valid := ⟨row208_valid, tree207_valid, True.intro⟩

def tree210 : Tree := .node row210 Tree.empty Tree.empty
theorem tree210_valid : tree210.Valid := ⟨row210_valid, True.intro, True.intro⟩

def tree209 : Tree := .node row209 tree208 tree210
theorem tree209_valid : tree209.Valid := ⟨row209_valid, tree208_valid, tree210_valid⟩

def tree212 : Tree := .node row212 Tree.empty Tree.empty
theorem tree212_valid : tree212.Valid := ⟨row212_valid, True.intro, True.intro⟩

def tree214 : Tree := .node row214 Tree.empty Tree.empty
theorem tree214_valid : tree214.Valid := ⟨row214_valid, True.intro, True.intro⟩

def tree213 : Tree := .node row213 tree212 tree214
theorem tree213_valid : tree213.Valid := ⟨row213_valid, tree212_valid, tree214_valid⟩

def tree211 : Tree := .node row211 tree209 tree213
theorem tree211_valid : tree211.Valid := ⟨row211_valid, tree209_valid, tree213_valid⟩

def tree216 : Tree := .node row216 Tree.empty Tree.empty
theorem tree216_valid : tree216.Valid := ⟨row216_valid, True.intro, True.intro⟩

def tree217 : Tree := .node row217 tree216 Tree.empty
theorem tree217_valid : tree217.Valid := ⟨row217_valid, tree216_valid, True.intro⟩

def tree219 : Tree := .node row219 Tree.empty Tree.empty
theorem tree219_valid : tree219.Valid := ⟨row219_valid, True.intro, True.intro⟩

def tree218 : Tree := .node row218 tree217 tree219
theorem tree218_valid : tree218.Valid := ⟨row218_valid, tree217_valid, tree219_valid⟩

def tree221 : Tree := .node row221 Tree.empty Tree.empty
theorem tree221_valid : tree221.Valid := ⟨row221_valid, True.intro, True.intro⟩

def tree223 : Tree := .node row223 Tree.empty Tree.empty
theorem tree223_valid : tree223.Valid := ⟨row223_valid, True.intro, True.intro⟩

def tree222 : Tree := .node row222 tree221 tree223
theorem tree222_valid : tree222.Valid := ⟨row222_valid, tree221_valid, tree223_valid⟩

def tree220 : Tree := .node row220 tree218 tree222
theorem tree220_valid : tree220.Valid := ⟨row220_valid, tree218_valid, tree222_valid⟩

def tree215 : Tree := .node row215 tree211 tree220
theorem tree215_valid : tree215.Valid := ⟨row215_valid, tree211_valid, tree220_valid⟩

def tree206 : Tree := .node row206 tree197 tree215
theorem tree206_valid : tree206.Valid := ⟨row206_valid, tree197_valid, tree215_valid⟩

def tree187 : Tree := .node row187 tree168 tree206
theorem tree187_valid : tree187.Valid := ⟨row187_valid, tree168_valid, tree206_valid⟩

def tree225 : Tree := .node row225 Tree.empty Tree.empty
theorem tree225_valid : tree225.Valid := ⟨row225_valid, True.intro, True.intro⟩

def tree226 : Tree := .node row226 tree225 Tree.empty
theorem tree226_valid : tree226.Valid := ⟨row226_valid, tree225_valid, True.intro⟩

def tree228 : Tree := .node row228 Tree.empty Tree.empty
theorem tree228_valid : tree228.Valid := ⟨row228_valid, True.intro, True.intro⟩

def tree227 : Tree := .node row227 tree226 tree228
theorem tree227_valid : tree227.Valid := ⟨row227_valid, tree226_valid, tree228_valid⟩

def tree230 : Tree := .node row230 Tree.empty Tree.empty
theorem tree230_valid : tree230.Valid := ⟨row230_valid, True.intro, True.intro⟩

def tree231 : Tree := .node row231 tree230 Tree.empty
theorem tree231_valid : tree231.Valid := ⟨row231_valid, tree230_valid, True.intro⟩

def tree233 : Tree := .node row233 Tree.empty Tree.empty
theorem tree233_valid : tree233.Valid := ⟨row233_valid, True.intro, True.intro⟩

def tree232 : Tree := .node row232 tree231 tree233
theorem tree232_valid : tree232.Valid := ⟨row232_valid, tree231_valid, tree233_valid⟩

def tree229 : Tree := .node row229 tree227 tree232
theorem tree229_valid : tree229.Valid := ⟨row229_valid, tree227_valid, tree232_valid⟩

def tree235 : Tree := .node row235 Tree.empty Tree.empty
theorem tree235_valid : tree235.Valid := ⟨row235_valid, True.intro, True.intro⟩

def tree236 : Tree := .node row236 tree235 Tree.empty
theorem tree236_valid : tree236.Valid := ⟨row236_valid, tree235_valid, True.intro⟩

def tree238 : Tree := .node row238 Tree.empty Tree.empty
theorem tree238_valid : tree238.Valid := ⟨row238_valid, True.intro, True.intro⟩

def tree237 : Tree := .node row237 tree236 tree238
theorem tree237_valid : tree237.Valid := ⟨row237_valid, tree236_valid, tree238_valid⟩

def tree240 : Tree := .node row240 Tree.empty Tree.empty
theorem tree240_valid : tree240.Valid := ⟨row240_valid, True.intro, True.intro⟩

def tree242 : Tree := .node row242 Tree.empty Tree.empty
theorem tree242_valid : tree242.Valid := ⟨row242_valid, True.intro, True.intro⟩

def tree241 : Tree := .node row241 tree240 tree242
theorem tree241_valid : tree241.Valid := ⟨row241_valid, tree240_valid, tree242_valid⟩

def tree239 : Tree := .node row239 tree237 tree241
theorem tree239_valid : tree239.Valid := ⟨row239_valid, tree237_valid, tree241_valid⟩

def tree234 : Tree := .node row234 tree229 tree239
theorem tree234_valid : tree234.Valid := ⟨row234_valid, tree229_valid, tree239_valid⟩

def tree244 : Tree := .node row244 Tree.empty Tree.empty
theorem tree244_valid : tree244.Valid := ⟨row244_valid, True.intro, True.intro⟩

def tree245 : Tree := .node row245 tree244 Tree.empty
theorem tree245_valid : tree245.Valid := ⟨row245_valid, tree244_valid, True.intro⟩

def tree247 : Tree := .node row247 Tree.empty Tree.empty
theorem tree247_valid : tree247.Valid := ⟨row247_valid, True.intro, True.intro⟩

def tree246 : Tree := .node row246 tree245 tree247
theorem tree246_valid : tree246.Valid := ⟨row246_valid, tree245_valid, tree247_valid⟩

def tree249 : Tree := .node row249 Tree.empty Tree.empty
theorem tree249_valid : tree249.Valid := ⟨row249_valid, True.intro, True.intro⟩

def tree251 : Tree := .node row251 Tree.empty Tree.empty
theorem tree251_valid : tree251.Valid := ⟨row251_valid, True.intro, True.intro⟩

def tree250 : Tree := .node row250 tree249 tree251
theorem tree250_valid : tree250.Valid := ⟨row250_valid, tree249_valid, tree251_valid⟩

def tree248 : Tree := .node row248 tree246 tree250
theorem tree248_valid : tree248.Valid := ⟨row248_valid, tree246_valid, tree250_valid⟩

def tree253 : Tree := .node row253 Tree.empty Tree.empty
theorem tree253_valid : tree253.Valid := ⟨row253_valid, True.intro, True.intro⟩

def tree254 : Tree := .node row254 tree253 Tree.empty
theorem tree254_valid : tree254.Valid := ⟨row254_valid, tree253_valid, True.intro⟩

def tree256 : Tree := .node row256 Tree.empty Tree.empty
theorem tree256_valid : tree256.Valid := ⟨row256_valid, True.intro, True.intro⟩

def tree255 : Tree := .node row255 tree254 tree256
theorem tree255_valid : tree255.Valid := ⟨row255_valid, tree254_valid, tree256_valid⟩

def tree258 : Tree := .node row258 Tree.empty Tree.empty
theorem tree258_valid : tree258.Valid := ⟨row258_valid, True.intro, True.intro⟩

def tree260 : Tree := .node row260 Tree.empty Tree.empty
theorem tree260_valid : tree260.Valid := ⟨row260_valid, True.intro, True.intro⟩

def tree259 : Tree := .node row259 tree258 tree260
theorem tree259_valid : tree259.Valid := ⟨row259_valid, tree258_valid, tree260_valid⟩

def tree257 : Tree := .node row257 tree255 tree259
theorem tree257_valid : tree257.Valid := ⟨row257_valid, tree255_valid, tree259_valid⟩

def tree252 : Tree := .node row252 tree248 tree257
theorem tree252_valid : tree252.Valid := ⟨row252_valid, tree248_valid, tree257_valid⟩

def tree243 : Tree := .node row243 tree234 tree252
theorem tree243_valid : tree243.Valid := ⟨row243_valid, tree234_valid, tree252_valid⟩

def tree262 : Tree := .node row262 Tree.empty Tree.empty
theorem tree262_valid : tree262.Valid := ⟨row262_valid, True.intro, True.intro⟩

def tree263 : Tree := .node row263 tree262 Tree.empty
theorem tree263_valid : tree263.Valid := ⟨row263_valid, tree262_valid, True.intro⟩

def tree265 : Tree := .node row265 Tree.empty Tree.empty
theorem tree265_valid : tree265.Valid := ⟨row265_valid, True.intro, True.intro⟩

def tree264 : Tree := .node row264 tree263 tree265
theorem tree264_valid : tree264.Valid := ⟨row264_valid, tree263_valid, tree265_valid⟩

def tree267 : Tree := .node row267 Tree.empty Tree.empty
theorem tree267_valid : tree267.Valid := ⟨row267_valid, True.intro, True.intro⟩

def tree268 : Tree := .node row268 tree267 Tree.empty
theorem tree268_valid : tree268.Valid := ⟨row268_valid, tree267_valid, True.intro⟩

def tree270 : Tree := .node row270 Tree.empty Tree.empty
theorem tree270_valid : tree270.Valid := ⟨row270_valid, True.intro, True.intro⟩

def tree269 : Tree := .node row269 tree268 tree270
theorem tree269_valid : tree269.Valid := ⟨row269_valid, tree268_valid, tree270_valid⟩

def tree266 : Tree := .node row266 tree264 tree269
theorem tree266_valid : tree266.Valid := ⟨row266_valid, tree264_valid, tree269_valid⟩

def tree272 : Tree := .node row272 Tree.empty Tree.empty
theorem tree272_valid : tree272.Valid := ⟨row272_valid, True.intro, True.intro⟩

def tree273 : Tree := .node row273 tree272 Tree.empty
theorem tree273_valid : tree273.Valid := ⟨row273_valid, tree272_valid, True.intro⟩

def tree275 : Tree := .node row275 Tree.empty Tree.empty
theorem tree275_valid : tree275.Valid := ⟨row275_valid, True.intro, True.intro⟩

def tree274 : Tree := .node row274 tree273 tree275
theorem tree274_valid : tree274.Valid := ⟨row274_valid, tree273_valid, tree275_valid⟩

def tree277 : Tree := .node row277 Tree.empty Tree.empty
theorem tree277_valid : tree277.Valid := ⟨row277_valid, True.intro, True.intro⟩

def tree279 : Tree := .node row279 Tree.empty Tree.empty
theorem tree279_valid : tree279.Valid := ⟨row279_valid, True.intro, True.intro⟩

def tree278 : Tree := .node row278 tree277 tree279
theorem tree278_valid : tree278.Valid := ⟨row278_valid, tree277_valid, tree279_valid⟩

def tree276 : Tree := .node row276 tree274 tree278
theorem tree276_valid : tree276.Valid := ⟨row276_valid, tree274_valid, tree278_valid⟩

def tree271 : Tree := .node row271 tree266 tree276
theorem tree271_valid : tree271.Valid := ⟨row271_valid, tree266_valid, tree276_valid⟩

def tree281 : Tree := .node row281 Tree.empty Tree.empty
theorem tree281_valid : tree281.Valid := ⟨row281_valid, True.intro, True.intro⟩

def tree282 : Tree := .node row282 tree281 Tree.empty
theorem tree282_valid : tree282.Valid := ⟨row282_valid, tree281_valid, True.intro⟩

def tree284 : Tree := .node row284 Tree.empty Tree.empty
theorem tree284_valid : tree284.Valid := ⟨row284_valid, True.intro, True.intro⟩

def tree283 : Tree := .node row283 tree282 tree284
theorem tree283_valid : tree283.Valid := ⟨row283_valid, tree282_valid, tree284_valid⟩

def tree286 : Tree := .node row286 Tree.empty Tree.empty
theorem tree286_valid : tree286.Valid := ⟨row286_valid, True.intro, True.intro⟩

def tree288 : Tree := .node row288 Tree.empty Tree.empty
theorem tree288_valid : tree288.Valid := ⟨row288_valid, True.intro, True.intro⟩

def tree287 : Tree := .node row287 tree286 tree288
theorem tree287_valid : tree287.Valid := ⟨row287_valid, tree286_valid, tree288_valid⟩

def tree285 : Tree := .node row285 tree283 tree287
theorem tree285_valid : tree285.Valid := ⟨row285_valid, tree283_valid, tree287_valid⟩

def tree290 : Tree := .node row290 Tree.empty Tree.empty
theorem tree290_valid : tree290.Valid := ⟨row290_valid, True.intro, True.intro⟩

def tree291 : Tree := .node row291 tree290 Tree.empty
theorem tree291_valid : tree291.Valid := ⟨row291_valid, tree290_valid, True.intro⟩

def tree293 : Tree := .node row293 Tree.empty Tree.empty
theorem tree293_valid : tree293.Valid := ⟨row293_valid, True.intro, True.intro⟩

def tree292 : Tree := .node row292 tree291 tree293
theorem tree292_valid : tree292.Valid := ⟨row292_valid, tree291_valid, tree293_valid⟩

def tree295 : Tree := .node row295 Tree.empty Tree.empty
theorem tree295_valid : tree295.Valid := ⟨row295_valid, True.intro, True.intro⟩

def tree297 : Tree := .node row297 Tree.empty Tree.empty
theorem tree297_valid : tree297.Valid := ⟨row297_valid, True.intro, True.intro⟩

def tree296 : Tree := .node row296 tree295 tree297
theorem tree296_valid : tree296.Valid := ⟨row296_valid, tree295_valid, tree297_valid⟩

def tree294 : Tree := .node row294 tree292 tree296
theorem tree294_valid : tree294.Valid := ⟨row294_valid, tree292_valid, tree296_valid⟩

def tree289 : Tree := .node row289 tree285 tree294
theorem tree289_valid : tree289.Valid := ⟨row289_valid, tree285_valid, tree294_valid⟩

def tree280 : Tree := .node row280 tree271 tree289
theorem tree280_valid : tree280.Valid := ⟨row280_valid, tree271_valid, tree289_valid⟩

def tree261 : Tree := .node row261 tree243 tree280
theorem tree261_valid : tree261.Valid := ⟨row261_valid, tree243_valid, tree280_valid⟩

def tree224 : Tree := .node row224 tree187 tree261
theorem tree224_valid : tree224.Valid := ⟨row224_valid, tree187_valid, tree261_valid⟩

def tree149 : Tree := .node row149 tree74 tree224
theorem tree149_valid : tree149.Valid := ⟨row149_valid, tree74_valid, tree224_valid⟩

def tree299 : Tree := .node row299 Tree.empty Tree.empty
theorem tree299_valid : tree299.Valid := ⟨row299_valid, True.intro, True.intro⟩

def tree300 : Tree := .node row300 tree299 Tree.empty
theorem tree300_valid : tree300.Valid := ⟨row300_valid, tree299_valid, True.intro⟩

def tree302 : Tree := .node row302 Tree.empty Tree.empty
theorem tree302_valid : tree302.Valid := ⟨row302_valid, True.intro, True.intro⟩

def tree301 : Tree := .node row301 tree300 tree302
theorem tree301_valid : tree301.Valid := ⟨row301_valid, tree300_valid, tree302_valid⟩

def tree304 : Tree := .node row304 Tree.empty Tree.empty
theorem tree304_valid : tree304.Valid := ⟨row304_valid, True.intro, True.intro⟩

def tree305 : Tree := .node row305 tree304 Tree.empty
theorem tree305_valid : tree305.Valid := ⟨row305_valid, tree304_valid, True.intro⟩

def tree307 : Tree := .node row307 Tree.empty Tree.empty
theorem tree307_valid : tree307.Valid := ⟨row307_valid, True.intro, True.intro⟩

def tree306 : Tree := .node row306 tree305 tree307
theorem tree306_valid : tree306.Valid := ⟨row306_valid, tree305_valid, tree307_valid⟩

def tree303 : Tree := .node row303 tree301 tree306
theorem tree303_valid : tree303.Valid := ⟨row303_valid, tree301_valid, tree306_valid⟩

def tree309 : Tree := .node row309 Tree.empty Tree.empty
theorem tree309_valid : tree309.Valid := ⟨row309_valid, True.intro, True.intro⟩

def tree310 : Tree := .node row310 tree309 Tree.empty
theorem tree310_valid : tree310.Valid := ⟨row310_valid, tree309_valid, True.intro⟩

def tree312 : Tree := .node row312 Tree.empty Tree.empty
theorem tree312_valid : tree312.Valid := ⟨row312_valid, True.intro, True.intro⟩

def tree311 : Tree := .node row311 tree310 tree312
theorem tree311_valid : tree311.Valid := ⟨row311_valid, tree310_valid, tree312_valid⟩

def tree314 : Tree := .node row314 Tree.empty Tree.empty
theorem tree314_valid : tree314.Valid := ⟨row314_valid, True.intro, True.intro⟩

def tree316 : Tree := .node row316 Tree.empty Tree.empty
theorem tree316_valid : tree316.Valid := ⟨row316_valid, True.intro, True.intro⟩

def tree315 : Tree := .node row315 tree314 tree316
theorem tree315_valid : tree315.Valid := ⟨row315_valid, tree314_valid, tree316_valid⟩

def tree313 : Tree := .node row313 tree311 tree315
theorem tree313_valid : tree313.Valid := ⟨row313_valid, tree311_valid, tree315_valid⟩

def tree308 : Tree := .node row308 tree303 tree313
theorem tree308_valid : tree308.Valid := ⟨row308_valid, tree303_valid, tree313_valid⟩

def tree318 : Tree := .node row318 Tree.empty Tree.empty
theorem tree318_valid : tree318.Valid := ⟨row318_valid, True.intro, True.intro⟩

def tree319 : Tree := .node row319 tree318 Tree.empty
theorem tree319_valid : tree319.Valid := ⟨row319_valid, tree318_valid, True.intro⟩

def tree321 : Tree := .node row321 Tree.empty Tree.empty
theorem tree321_valid : tree321.Valid := ⟨row321_valid, True.intro, True.intro⟩

def tree320 : Tree := .node row320 tree319 tree321
theorem tree320_valid : tree320.Valid := ⟨row320_valid, tree319_valid, tree321_valid⟩

def tree323 : Tree := .node row323 Tree.empty Tree.empty
theorem tree323_valid : tree323.Valid := ⟨row323_valid, True.intro, True.intro⟩

def tree324 : Tree := .node row324 tree323 Tree.empty
theorem tree324_valid : tree324.Valid := ⟨row324_valid, tree323_valid, True.intro⟩

def tree326 : Tree := .node row326 Tree.empty Tree.empty
theorem tree326_valid : tree326.Valid := ⟨row326_valid, True.intro, True.intro⟩

def tree325 : Tree := .node row325 tree324 tree326
theorem tree325_valid : tree325.Valid := ⟨row325_valid, tree324_valid, tree326_valid⟩

def tree322 : Tree := .node row322 tree320 tree325
theorem tree322_valid : tree322.Valid := ⟨row322_valid, tree320_valid, tree325_valid⟩

def tree328 : Tree := .node row328 Tree.empty Tree.empty
theorem tree328_valid : tree328.Valid := ⟨row328_valid, True.intro, True.intro⟩

def tree329 : Tree := .node row329 tree328 Tree.empty
theorem tree329_valid : tree329.Valid := ⟨row329_valid, tree328_valid, True.intro⟩

def tree331 : Tree := .node row331 Tree.empty Tree.empty
theorem tree331_valid : tree331.Valid := ⟨row331_valid, True.intro, True.intro⟩

def tree330 : Tree := .node row330 tree329 tree331
theorem tree330_valid : tree330.Valid := ⟨row330_valid, tree329_valid, tree331_valid⟩

def tree333 : Tree := .node row333 Tree.empty Tree.empty
theorem tree333_valid : tree333.Valid := ⟨row333_valid, True.intro, True.intro⟩

def tree335 : Tree := .node row335 Tree.empty Tree.empty
theorem tree335_valid : tree335.Valid := ⟨row335_valid, True.intro, True.intro⟩

def tree334 : Tree := .node row334 tree333 tree335
theorem tree334_valid : tree334.Valid := ⟨row334_valid, tree333_valid, tree335_valid⟩

def tree332 : Tree := .node row332 tree330 tree334
theorem tree332_valid : tree332.Valid := ⟨row332_valid, tree330_valid, tree334_valid⟩

def tree327 : Tree := .node row327 tree322 tree332
theorem tree327_valid : tree327.Valid := ⟨row327_valid, tree322_valid, tree332_valid⟩

def tree317 : Tree := .node row317 tree308 tree327
theorem tree317_valid : tree317.Valid := ⟨row317_valid, tree308_valid, tree327_valid⟩

def tree337 : Tree := .node row337 Tree.empty Tree.empty
theorem tree337_valid : tree337.Valid := ⟨row337_valid, True.intro, True.intro⟩

def tree338 : Tree := .node row338 tree337 Tree.empty
theorem tree338_valid : tree338.Valid := ⟨row338_valid, tree337_valid, True.intro⟩

def tree340 : Tree := .node row340 Tree.empty Tree.empty
theorem tree340_valid : tree340.Valid := ⟨row340_valid, True.intro, True.intro⟩

def tree339 : Tree := .node row339 tree338 tree340
theorem tree339_valid : tree339.Valid := ⟨row339_valid, tree338_valid, tree340_valid⟩

def tree342 : Tree := .node row342 Tree.empty Tree.empty
theorem tree342_valid : tree342.Valid := ⟨row342_valid, True.intro, True.intro⟩

def tree343 : Tree := .node row343 tree342 Tree.empty
theorem tree343_valid : tree343.Valid := ⟨row343_valid, tree342_valid, True.intro⟩

def tree345 : Tree := .node row345 Tree.empty Tree.empty
theorem tree345_valid : tree345.Valid := ⟨row345_valid, True.intro, True.intro⟩

def tree344 : Tree := .node row344 tree343 tree345
theorem tree344_valid : tree344.Valid := ⟨row344_valid, tree343_valid, tree345_valid⟩

def tree341 : Tree := .node row341 tree339 tree344
theorem tree341_valid : tree341.Valid := ⟨row341_valid, tree339_valid, tree344_valid⟩

def tree347 : Tree := .node row347 Tree.empty Tree.empty
theorem tree347_valid : tree347.Valid := ⟨row347_valid, True.intro, True.intro⟩

def tree348 : Tree := .node row348 tree347 Tree.empty
theorem tree348_valid : tree348.Valid := ⟨row348_valid, tree347_valid, True.intro⟩

def tree350 : Tree := .node row350 Tree.empty Tree.empty
theorem tree350_valid : tree350.Valid := ⟨row350_valid, True.intro, True.intro⟩

def tree349 : Tree := .node row349 tree348 tree350
theorem tree349_valid : tree349.Valid := ⟨row349_valid, tree348_valid, tree350_valid⟩

def tree352 : Tree := .node row352 Tree.empty Tree.empty
theorem tree352_valid : tree352.Valid := ⟨row352_valid, True.intro, True.intro⟩

def tree354 : Tree := .node row354 Tree.empty Tree.empty
theorem tree354_valid : tree354.Valid := ⟨row354_valid, True.intro, True.intro⟩

def tree353 : Tree := .node row353 tree352 tree354
theorem tree353_valid : tree353.Valid := ⟨row353_valid, tree352_valid, tree354_valid⟩

def tree351 : Tree := .node row351 tree349 tree353
theorem tree351_valid : tree351.Valid := ⟨row351_valid, tree349_valid, tree353_valid⟩

def tree346 : Tree := .node row346 tree341 tree351
theorem tree346_valid : tree346.Valid := ⟨row346_valid, tree341_valid, tree351_valid⟩

def tree356 : Tree := .node row356 Tree.empty Tree.empty
theorem tree356_valid : tree356.Valid := ⟨row356_valid, True.intro, True.intro⟩

def tree357 : Tree := .node row357 tree356 Tree.empty
theorem tree357_valid : tree357.Valid := ⟨row357_valid, tree356_valid, True.intro⟩

def tree359 : Tree := .node row359 Tree.empty Tree.empty
theorem tree359_valid : tree359.Valid := ⟨row359_valid, True.intro, True.intro⟩

def tree358 : Tree := .node row358 tree357 tree359
theorem tree358_valid : tree358.Valid := ⟨row358_valid, tree357_valid, tree359_valid⟩

def tree361 : Tree := .node row361 Tree.empty Tree.empty
theorem tree361_valid : tree361.Valid := ⟨row361_valid, True.intro, True.intro⟩

def tree363 : Tree := .node row363 Tree.empty Tree.empty
theorem tree363_valid : tree363.Valid := ⟨row363_valid, True.intro, True.intro⟩

def tree362 : Tree := .node row362 tree361 tree363
theorem tree362_valid : tree362.Valid := ⟨row362_valid, tree361_valid, tree363_valid⟩

def tree360 : Tree := .node row360 tree358 tree362
theorem tree360_valid : tree360.Valid := ⟨row360_valid, tree358_valid, tree362_valid⟩

def tree365 : Tree := .node row365 Tree.empty Tree.empty
theorem tree365_valid : tree365.Valid := ⟨row365_valid, True.intro, True.intro⟩

def tree366 : Tree := .node row366 tree365 Tree.empty
theorem tree366_valid : tree366.Valid := ⟨row366_valid, tree365_valid, True.intro⟩

def tree368 : Tree := .node row368 Tree.empty Tree.empty
theorem tree368_valid : tree368.Valid := ⟨row368_valid, True.intro, True.intro⟩

def tree367 : Tree := .node row367 tree366 tree368
theorem tree367_valid : tree367.Valid := ⟨row367_valid, tree366_valid, tree368_valid⟩

def tree370 : Tree := .node row370 Tree.empty Tree.empty
theorem tree370_valid : tree370.Valid := ⟨row370_valid, True.intro, True.intro⟩

def tree372 : Tree := .node row372 Tree.empty Tree.empty
theorem tree372_valid : tree372.Valid := ⟨row372_valid, True.intro, True.intro⟩

def tree371 : Tree := .node row371 tree370 tree372
theorem tree371_valid : tree371.Valid := ⟨row371_valid, tree370_valid, tree372_valid⟩

def tree369 : Tree := .node row369 tree367 tree371
theorem tree369_valid : tree369.Valid := ⟨row369_valid, tree367_valid, tree371_valid⟩

def tree364 : Tree := .node row364 tree360 tree369
theorem tree364_valid : tree364.Valid := ⟨row364_valid, tree360_valid, tree369_valid⟩

def tree355 : Tree := .node row355 tree346 tree364
theorem tree355_valid : tree355.Valid := ⟨row355_valid, tree346_valid, tree364_valid⟩

def tree336 : Tree := .node row336 tree317 tree355
theorem tree336_valid : tree336.Valid := ⟨row336_valid, tree317_valid, tree355_valid⟩

def tree374 : Tree := .node row374 Tree.empty Tree.empty
theorem tree374_valid : tree374.Valid := ⟨row374_valid, True.intro, True.intro⟩

def tree375 : Tree := .node row375 tree374 Tree.empty
theorem tree375_valid : tree375.Valid := ⟨row375_valid, tree374_valid, True.intro⟩

def tree377 : Tree := .node row377 Tree.empty Tree.empty
theorem tree377_valid : tree377.Valid := ⟨row377_valid, True.intro, True.intro⟩

def tree376 : Tree := .node row376 tree375 tree377
theorem tree376_valid : tree376.Valid := ⟨row376_valid, tree375_valid, tree377_valid⟩

def tree379 : Tree := .node row379 Tree.empty Tree.empty
theorem tree379_valid : tree379.Valid := ⟨row379_valid, True.intro, True.intro⟩

def tree380 : Tree := .node row380 tree379 Tree.empty
theorem tree380_valid : tree380.Valid := ⟨row380_valid, tree379_valid, True.intro⟩

def tree382 : Tree := .node row382 Tree.empty Tree.empty
theorem tree382_valid : tree382.Valid := ⟨row382_valid, True.intro, True.intro⟩

def tree381 : Tree := .node row381 tree380 tree382
theorem tree381_valid : tree381.Valid := ⟨row381_valid, tree380_valid, tree382_valid⟩

def tree378 : Tree := .node row378 tree376 tree381
theorem tree378_valid : tree378.Valid := ⟨row378_valid, tree376_valid, tree381_valid⟩

def tree384 : Tree := .node row384 Tree.empty Tree.empty
theorem tree384_valid : tree384.Valid := ⟨row384_valid, True.intro, True.intro⟩

def tree385 : Tree := .node row385 tree384 Tree.empty
theorem tree385_valid : tree385.Valid := ⟨row385_valid, tree384_valid, True.intro⟩

def tree387 : Tree := .node row387 Tree.empty Tree.empty
theorem tree387_valid : tree387.Valid := ⟨row387_valid, True.intro, True.intro⟩

def tree386 : Tree := .node row386 tree385 tree387
theorem tree386_valid : tree386.Valid := ⟨row386_valid, tree385_valid, tree387_valid⟩

def tree389 : Tree := .node row389 Tree.empty Tree.empty
theorem tree389_valid : tree389.Valid := ⟨row389_valid, True.intro, True.intro⟩

def tree391 : Tree := .node row391 Tree.empty Tree.empty
theorem tree391_valid : tree391.Valid := ⟨row391_valid, True.intro, True.intro⟩

def tree390 : Tree := .node row390 tree389 tree391
theorem tree390_valid : tree390.Valid := ⟨row390_valid, tree389_valid, tree391_valid⟩

def tree388 : Tree := .node row388 tree386 tree390
theorem tree388_valid : tree388.Valid := ⟨row388_valid, tree386_valid, tree390_valid⟩

def tree383 : Tree := .node row383 tree378 tree388
theorem tree383_valid : tree383.Valid := ⟨row383_valid, tree378_valid, tree388_valid⟩

def tree393 : Tree := .node row393 Tree.empty Tree.empty
theorem tree393_valid : tree393.Valid := ⟨row393_valid, True.intro, True.intro⟩

def tree394 : Tree := .node row394 tree393 Tree.empty
theorem tree394_valid : tree394.Valid := ⟨row394_valid, tree393_valid, True.intro⟩

def tree396 : Tree := .node row396 Tree.empty Tree.empty
theorem tree396_valid : tree396.Valid := ⟨row396_valid, True.intro, True.intro⟩

def tree395 : Tree := .node row395 tree394 tree396
theorem tree395_valid : tree395.Valid := ⟨row395_valid, tree394_valid, tree396_valid⟩

def tree398 : Tree := .node row398 Tree.empty Tree.empty
theorem tree398_valid : tree398.Valid := ⟨row398_valid, True.intro, True.intro⟩

def tree400 : Tree := .node row400 Tree.empty Tree.empty
theorem tree400_valid : tree400.Valid := ⟨row400_valid, True.intro, True.intro⟩

def tree399 : Tree := .node row399 tree398 tree400
theorem tree399_valid : tree399.Valid := ⟨row399_valid, tree398_valid, tree400_valid⟩

def tree397 : Tree := .node row397 tree395 tree399
theorem tree397_valid : tree397.Valid := ⟨row397_valid, tree395_valid, tree399_valid⟩

def tree402 : Tree := .node row402 Tree.empty Tree.empty
theorem tree402_valid : tree402.Valid := ⟨row402_valid, True.intro, True.intro⟩

def tree403 : Tree := .node row403 tree402 Tree.empty
theorem tree403_valid : tree403.Valid := ⟨row403_valid, tree402_valid, True.intro⟩

def tree405 : Tree := .node row405 Tree.empty Tree.empty
theorem tree405_valid : tree405.Valid := ⟨row405_valid, True.intro, True.intro⟩

def tree404 : Tree := .node row404 tree403 tree405
theorem tree404_valid : tree404.Valid := ⟨row404_valid, tree403_valid, tree405_valid⟩

def tree407 : Tree := .node row407 Tree.empty Tree.empty
theorem tree407_valid : tree407.Valid := ⟨row407_valid, True.intro, True.intro⟩

def tree409 : Tree := .node row409 Tree.empty Tree.empty
theorem tree409_valid : tree409.Valid := ⟨row409_valid, True.intro, True.intro⟩

def tree408 : Tree := .node row408 tree407 tree409
theorem tree408_valid : tree408.Valid := ⟨row408_valid, tree407_valid, tree409_valid⟩

def tree406 : Tree := .node row406 tree404 tree408
theorem tree406_valid : tree406.Valid := ⟨row406_valid, tree404_valid, tree408_valid⟩

def tree401 : Tree := .node row401 tree397 tree406
theorem tree401_valid : tree401.Valid := ⟨row401_valid, tree397_valid, tree406_valid⟩

def tree392 : Tree := .node row392 tree383 tree401
theorem tree392_valid : tree392.Valid := ⟨row392_valid, tree383_valid, tree401_valid⟩

def tree411 : Tree := .node row411 Tree.empty Tree.empty
theorem tree411_valid : tree411.Valid := ⟨row411_valid, True.intro, True.intro⟩

def tree412 : Tree := .node row412 tree411 Tree.empty
theorem tree412_valid : tree412.Valid := ⟨row412_valid, tree411_valid, True.intro⟩

def tree414 : Tree := .node row414 Tree.empty Tree.empty
theorem tree414_valid : tree414.Valid := ⟨row414_valid, True.intro, True.intro⟩

def tree413 : Tree := .node row413 tree412 tree414
theorem tree413_valid : tree413.Valid := ⟨row413_valid, tree412_valid, tree414_valid⟩

def tree416 : Tree := .node row416 Tree.empty Tree.empty
theorem tree416_valid : tree416.Valid := ⟨row416_valid, True.intro, True.intro⟩

def tree417 : Tree := .node row417 tree416 Tree.empty
theorem tree417_valid : tree417.Valid := ⟨row417_valid, tree416_valid, True.intro⟩

def tree419 : Tree := .node row419 Tree.empty Tree.empty
theorem tree419_valid : tree419.Valid := ⟨row419_valid, True.intro, True.intro⟩

def tree418 : Tree := .node row418 tree417 tree419
theorem tree418_valid : tree418.Valid := ⟨row418_valid, tree417_valid, tree419_valid⟩

def tree415 : Tree := .node row415 tree413 tree418
theorem tree415_valid : tree415.Valid := ⟨row415_valid, tree413_valid, tree418_valid⟩

def tree421 : Tree := .node row421 Tree.empty Tree.empty
theorem tree421_valid : tree421.Valid := ⟨row421_valid, True.intro, True.intro⟩

def tree422 : Tree := .node row422 tree421 Tree.empty
theorem tree422_valid : tree422.Valid := ⟨row422_valid, tree421_valid, True.intro⟩

def tree424 : Tree := .node row424 Tree.empty Tree.empty
theorem tree424_valid : tree424.Valid := ⟨row424_valid, True.intro, True.intro⟩

def tree423 : Tree := .node row423 tree422 tree424
theorem tree423_valid : tree423.Valid := ⟨row423_valid, tree422_valid, tree424_valid⟩

def tree426 : Tree := .node row426 Tree.empty Tree.empty
theorem tree426_valid : tree426.Valid := ⟨row426_valid, True.intro, True.intro⟩

def tree428 : Tree := .node row428 Tree.empty Tree.empty
theorem tree428_valid : tree428.Valid := ⟨row428_valid, True.intro, True.intro⟩

def tree427 : Tree := .node row427 tree426 tree428
theorem tree427_valid : tree427.Valid := ⟨row427_valid, tree426_valid, tree428_valid⟩

def tree425 : Tree := .node row425 tree423 tree427
theorem tree425_valid : tree425.Valid := ⟨row425_valid, tree423_valid, tree427_valid⟩

def tree420 : Tree := .node row420 tree415 tree425
theorem tree420_valid : tree420.Valid := ⟨row420_valid, tree415_valid, tree425_valid⟩

def tree430 : Tree := .node row430 Tree.empty Tree.empty
theorem tree430_valid : tree430.Valid := ⟨row430_valid, True.intro, True.intro⟩

def tree431 : Tree := .node row431 tree430 Tree.empty
theorem tree431_valid : tree431.Valid := ⟨row431_valid, tree430_valid, True.intro⟩

def tree433 : Tree := .node row433 Tree.empty Tree.empty
theorem tree433_valid : tree433.Valid := ⟨row433_valid, True.intro, True.intro⟩

def tree432 : Tree := .node row432 tree431 tree433
theorem tree432_valid : tree432.Valid := ⟨row432_valid, tree431_valid, tree433_valid⟩

def tree435 : Tree := .node row435 Tree.empty Tree.empty
theorem tree435_valid : tree435.Valid := ⟨row435_valid, True.intro, True.intro⟩

def tree437 : Tree := .node row437 Tree.empty Tree.empty
theorem tree437_valid : tree437.Valid := ⟨row437_valid, True.intro, True.intro⟩

def tree436 : Tree := .node row436 tree435 tree437
theorem tree436_valid : tree436.Valid := ⟨row436_valid, tree435_valid, tree437_valid⟩

def tree434 : Tree := .node row434 tree432 tree436
theorem tree434_valid : tree434.Valid := ⟨row434_valid, tree432_valid, tree436_valid⟩

def tree439 : Tree := .node row439 Tree.empty Tree.empty
theorem tree439_valid : tree439.Valid := ⟨row439_valid, True.intro, True.intro⟩

def tree440 : Tree := .node row440 tree439 Tree.empty
theorem tree440_valid : tree440.Valid := ⟨row440_valid, tree439_valid, True.intro⟩

def tree442 : Tree := .node row442 Tree.empty Tree.empty
theorem tree442_valid : tree442.Valid := ⟨row442_valid, True.intro, True.intro⟩

def tree441 : Tree := .node row441 tree440 tree442
theorem tree441_valid : tree441.Valid := ⟨row441_valid, tree440_valid, tree442_valid⟩

def tree444 : Tree := .node row444 Tree.empty Tree.empty
theorem tree444_valid : tree444.Valid := ⟨row444_valid, True.intro, True.intro⟩

def tree446 : Tree := .node row446 Tree.empty Tree.empty
theorem tree446_valid : tree446.Valid := ⟨row446_valid, True.intro, True.intro⟩

def tree445 : Tree := .node row445 tree444 tree446
theorem tree445_valid : tree445.Valid := ⟨row445_valid, tree444_valid, tree446_valid⟩

def tree443 : Tree := .node row443 tree441 tree445
theorem tree443_valid : tree443.Valid := ⟨row443_valid, tree441_valid, tree445_valid⟩

def tree438 : Tree := .node row438 tree434 tree443
theorem tree438_valid : tree438.Valid := ⟨row438_valid, tree434_valid, tree443_valid⟩

def tree429 : Tree := .node row429 tree420 tree438
theorem tree429_valid : tree429.Valid := ⟨row429_valid, tree420_valid, tree438_valid⟩

def tree410 : Tree := .node row410 tree392 tree429
theorem tree410_valid : tree410.Valid := ⟨row410_valid, tree392_valid, tree429_valid⟩

def tree373 : Tree := .node row373 tree336 tree410
theorem tree373_valid : tree373.Valid := ⟨row373_valid, tree336_valid, tree410_valid⟩

def tree448 : Tree := .node row448 Tree.empty Tree.empty
theorem tree448_valid : tree448.Valid := ⟨row448_valid, True.intro, True.intro⟩

def tree449 : Tree := .node row449 tree448 Tree.empty
theorem tree449_valid : tree449.Valid := ⟨row449_valid, tree448_valid, True.intro⟩

def tree451 : Tree := .node row451 Tree.empty Tree.empty
theorem tree451_valid : tree451.Valid := ⟨row451_valid, True.intro, True.intro⟩

def tree450 : Tree := .node row450 tree449 tree451
theorem tree450_valid : tree450.Valid := ⟨row450_valid, tree449_valid, tree451_valid⟩

def tree453 : Tree := .node row453 Tree.empty Tree.empty
theorem tree453_valid : tree453.Valid := ⟨row453_valid, True.intro, True.intro⟩

def tree454 : Tree := .node row454 tree453 Tree.empty
theorem tree454_valid : tree454.Valid := ⟨row454_valid, tree453_valid, True.intro⟩

def tree456 : Tree := .node row456 Tree.empty Tree.empty
theorem tree456_valid : tree456.Valid := ⟨row456_valid, True.intro, True.intro⟩

def tree455 : Tree := .node row455 tree454 tree456
theorem tree455_valid : tree455.Valid := ⟨row455_valid, tree454_valid, tree456_valid⟩

def tree452 : Tree := .node row452 tree450 tree455
theorem tree452_valid : tree452.Valid := ⟨row452_valid, tree450_valid, tree455_valid⟩

def tree458 : Tree := .node row458 Tree.empty Tree.empty
theorem tree458_valid : tree458.Valid := ⟨row458_valid, True.intro, True.intro⟩

def tree459 : Tree := .node row459 tree458 Tree.empty
theorem tree459_valid : tree459.Valid := ⟨row459_valid, tree458_valid, True.intro⟩

def tree461 : Tree := .node row461 Tree.empty Tree.empty
theorem tree461_valid : tree461.Valid := ⟨row461_valid, True.intro, True.intro⟩

def tree460 : Tree := .node row460 tree459 tree461
theorem tree460_valid : tree460.Valid := ⟨row460_valid, tree459_valid, tree461_valid⟩

def tree463 : Tree := .node row463 Tree.empty Tree.empty
theorem tree463_valid : tree463.Valid := ⟨row463_valid, True.intro, True.intro⟩

def tree465 : Tree := .node row465 Tree.empty Tree.empty
theorem tree465_valid : tree465.Valid := ⟨row465_valid, True.intro, True.intro⟩

def tree464 : Tree := .node row464 tree463 tree465
theorem tree464_valid : tree464.Valid := ⟨row464_valid, tree463_valid, tree465_valid⟩

def tree462 : Tree := .node row462 tree460 tree464
theorem tree462_valid : tree462.Valid := ⟨row462_valid, tree460_valid, tree464_valid⟩

def tree457 : Tree := .node row457 tree452 tree462
theorem tree457_valid : tree457.Valid := ⟨row457_valid, tree452_valid, tree462_valid⟩

def tree467 : Tree := .node row467 Tree.empty Tree.empty
theorem tree467_valid : tree467.Valid := ⟨row467_valid, True.intro, True.intro⟩

def tree468 : Tree := .node row468 tree467 Tree.empty
theorem tree468_valid : tree468.Valid := ⟨row468_valid, tree467_valid, True.intro⟩

def tree470 : Tree := .node row470 Tree.empty Tree.empty
theorem tree470_valid : tree470.Valid := ⟨row470_valid, True.intro, True.intro⟩

def tree469 : Tree := .node row469 tree468 tree470
theorem tree469_valid : tree469.Valid := ⟨row469_valid, tree468_valid, tree470_valid⟩

def tree472 : Tree := .node row472 Tree.empty Tree.empty
theorem tree472_valid : tree472.Valid := ⟨row472_valid, True.intro, True.intro⟩

def tree473 : Tree := .node row473 tree472 Tree.empty
theorem tree473_valid : tree473.Valid := ⟨row473_valid, tree472_valid, True.intro⟩

def tree475 : Tree := .node row475 Tree.empty Tree.empty
theorem tree475_valid : tree475.Valid := ⟨row475_valid, True.intro, True.intro⟩

def tree474 : Tree := .node row474 tree473 tree475
theorem tree474_valid : tree474.Valid := ⟨row474_valid, tree473_valid, tree475_valid⟩

def tree471 : Tree := .node row471 tree469 tree474
theorem tree471_valid : tree471.Valid := ⟨row471_valid, tree469_valid, tree474_valid⟩

def tree477 : Tree := .node row477 Tree.empty Tree.empty
theorem tree477_valid : tree477.Valid := ⟨row477_valid, True.intro, True.intro⟩

def tree478 : Tree := .node row478 tree477 Tree.empty
theorem tree478_valid : tree478.Valid := ⟨row478_valid, tree477_valid, True.intro⟩

def tree480 : Tree := .node row480 Tree.empty Tree.empty
theorem tree480_valid : tree480.Valid := ⟨row480_valid, True.intro, True.intro⟩

def tree479 : Tree := .node row479 tree478 tree480
theorem tree479_valid : tree479.Valid := ⟨row479_valid, tree478_valid, tree480_valid⟩

def tree482 : Tree := .node row482 Tree.empty Tree.empty
theorem tree482_valid : tree482.Valid := ⟨row482_valid, True.intro, True.intro⟩

def tree484 : Tree := .node row484 Tree.empty Tree.empty
theorem tree484_valid : tree484.Valid := ⟨row484_valid, True.intro, True.intro⟩

def tree483 : Tree := .node row483 tree482 tree484
theorem tree483_valid : tree483.Valid := ⟨row483_valid, tree482_valid, tree484_valid⟩

def tree481 : Tree := .node row481 tree479 tree483
theorem tree481_valid : tree481.Valid := ⟨row481_valid, tree479_valid, tree483_valid⟩

def tree476 : Tree := .node row476 tree471 tree481
theorem tree476_valid : tree476.Valid := ⟨row476_valid, tree471_valid, tree481_valid⟩

def tree466 : Tree := .node row466 tree457 tree476
theorem tree466_valid : tree466.Valid := ⟨row466_valid, tree457_valid, tree476_valid⟩

def tree486 : Tree := .node row486 Tree.empty Tree.empty
theorem tree486_valid : tree486.Valid := ⟨row486_valid, True.intro, True.intro⟩

def tree487 : Tree := .node row487 tree486 Tree.empty
theorem tree487_valid : tree487.Valid := ⟨row487_valid, tree486_valid, True.intro⟩

def tree489 : Tree := .node row489 Tree.empty Tree.empty
theorem tree489_valid : tree489.Valid := ⟨row489_valid, True.intro, True.intro⟩

def tree488 : Tree := .node row488 tree487 tree489
theorem tree488_valid : tree488.Valid := ⟨row488_valid, tree487_valid, tree489_valid⟩

def tree491 : Tree := .node row491 Tree.empty Tree.empty
theorem tree491_valid : tree491.Valid := ⟨row491_valid, True.intro, True.intro⟩

def tree492 : Tree := .node row492 tree491 Tree.empty
theorem tree492_valid : tree492.Valid := ⟨row492_valid, tree491_valid, True.intro⟩

def tree494 : Tree := .node row494 Tree.empty Tree.empty
theorem tree494_valid : tree494.Valid := ⟨row494_valid, True.intro, True.intro⟩

def tree493 : Tree := .node row493 tree492 tree494
theorem tree493_valid : tree493.Valid := ⟨row493_valid, tree492_valid, tree494_valid⟩

def tree490 : Tree := .node row490 tree488 tree493
theorem tree490_valid : tree490.Valid := ⟨row490_valid, tree488_valid, tree493_valid⟩

def tree496 : Tree := .node row496 Tree.empty Tree.empty
theorem tree496_valid : tree496.Valid := ⟨row496_valid, True.intro, True.intro⟩

def tree497 : Tree := .node row497 tree496 Tree.empty
theorem tree497_valid : tree497.Valid := ⟨row497_valid, tree496_valid, True.intro⟩

def tree499 : Tree := .node row499 Tree.empty Tree.empty
theorem tree499_valid : tree499.Valid := ⟨row499_valid, True.intro, True.intro⟩

def tree498 : Tree := .node row498 tree497 tree499
theorem tree498_valid : tree498.Valid := ⟨row498_valid, tree497_valid, tree499_valid⟩

def tree501 : Tree := .node row501 Tree.empty Tree.empty
theorem tree501_valid : tree501.Valid := ⟨row501_valid, True.intro, True.intro⟩

def tree503 : Tree := .node row503 Tree.empty Tree.empty
theorem tree503_valid : tree503.Valid := ⟨row503_valid, True.intro, True.intro⟩

def tree502 : Tree := .node row502 tree501 tree503
theorem tree502_valid : tree502.Valid := ⟨row502_valid, tree501_valid, tree503_valid⟩

def tree500 : Tree := .node row500 tree498 tree502
theorem tree500_valid : tree500.Valid := ⟨row500_valid, tree498_valid, tree502_valid⟩

def tree495 : Tree := .node row495 tree490 tree500
theorem tree495_valid : tree495.Valid := ⟨row495_valid, tree490_valid, tree500_valid⟩

def tree505 : Tree := .node row505 Tree.empty Tree.empty
theorem tree505_valid : tree505.Valid := ⟨row505_valid, True.intro, True.intro⟩

def tree506 : Tree := .node row506 tree505 Tree.empty
theorem tree506_valid : tree506.Valid := ⟨row506_valid, tree505_valid, True.intro⟩

def tree508 : Tree := .node row508 Tree.empty Tree.empty
theorem tree508_valid : tree508.Valid := ⟨row508_valid, True.intro, True.intro⟩

def tree507 : Tree := .node row507 tree506 tree508
theorem tree507_valid : tree507.Valid := ⟨row507_valid, tree506_valid, tree508_valid⟩

def tree510 : Tree := .node row510 Tree.empty Tree.empty
theorem tree510_valid : tree510.Valid := ⟨row510_valid, True.intro, True.intro⟩

def tree512 : Tree := .node row512 Tree.empty Tree.empty
theorem tree512_valid : tree512.Valid := ⟨row512_valid, True.intro, True.intro⟩

def tree511 : Tree := .node row511 tree510 tree512
theorem tree511_valid : tree511.Valid := ⟨row511_valid, tree510_valid, tree512_valid⟩

def tree509 : Tree := .node row509 tree507 tree511
theorem tree509_valid : tree509.Valid := ⟨row509_valid, tree507_valid, tree511_valid⟩

def tree514 : Tree := .node row514 Tree.empty Tree.empty
theorem tree514_valid : tree514.Valid := ⟨row514_valid, True.intro, True.intro⟩

def tree515 : Tree := .node row515 tree514 Tree.empty
theorem tree515_valid : tree515.Valid := ⟨row515_valid, tree514_valid, True.intro⟩

def tree517 : Tree := .node row517 Tree.empty Tree.empty
theorem tree517_valid : tree517.Valid := ⟨row517_valid, True.intro, True.intro⟩

def tree516 : Tree := .node row516 tree515 tree517
theorem tree516_valid : tree516.Valid := ⟨row516_valid, tree515_valid, tree517_valid⟩

def tree519 : Tree := .node row519 Tree.empty Tree.empty
theorem tree519_valid : tree519.Valid := ⟨row519_valid, True.intro, True.intro⟩

def tree521 : Tree := .node row521 Tree.empty Tree.empty
theorem tree521_valid : tree521.Valid := ⟨row521_valid, True.intro, True.intro⟩

def tree520 : Tree := .node row520 tree519 tree521
theorem tree520_valid : tree520.Valid := ⟨row520_valid, tree519_valid, tree521_valid⟩

def tree518 : Tree := .node row518 tree516 tree520
theorem tree518_valid : tree518.Valid := ⟨row518_valid, tree516_valid, tree520_valid⟩

def tree513 : Tree := .node row513 tree509 tree518
theorem tree513_valid : tree513.Valid := ⟨row513_valid, tree509_valid, tree518_valid⟩

def tree504 : Tree := .node row504 tree495 tree513
theorem tree504_valid : tree504.Valid := ⟨row504_valid, tree495_valid, tree513_valid⟩

def tree485 : Tree := .node row485 tree466 tree504
theorem tree485_valid : tree485.Valid := ⟨row485_valid, tree466_valid, tree504_valid⟩

def tree523 : Tree := .node row523 Tree.empty Tree.empty
theorem tree523_valid : tree523.Valid := ⟨row523_valid, True.intro, True.intro⟩

def tree524 : Tree := .node row524 tree523 Tree.empty
theorem tree524_valid : tree524.Valid := ⟨row524_valid, tree523_valid, True.intro⟩

def tree526 : Tree := .node row526 Tree.empty Tree.empty
theorem tree526_valid : tree526.Valid := ⟨row526_valid, True.intro, True.intro⟩

def tree525 : Tree := .node row525 tree524 tree526
theorem tree525_valid : tree525.Valid := ⟨row525_valid, tree524_valid, tree526_valid⟩

def tree528 : Tree := .node row528 Tree.empty Tree.empty
theorem tree528_valid : tree528.Valid := ⟨row528_valid, True.intro, True.intro⟩

def tree529 : Tree := .node row529 tree528 Tree.empty
theorem tree529_valid : tree529.Valid := ⟨row529_valid, tree528_valid, True.intro⟩

def tree531 : Tree := .node row531 Tree.empty Tree.empty
theorem tree531_valid : tree531.Valid := ⟨row531_valid, True.intro, True.intro⟩

def tree530 : Tree := .node row530 tree529 tree531
theorem tree530_valid : tree530.Valid := ⟨row530_valid, tree529_valid, tree531_valid⟩

def tree527 : Tree := .node row527 tree525 tree530
theorem tree527_valid : tree527.Valid := ⟨row527_valid, tree525_valid, tree530_valid⟩

def tree533 : Tree := .node row533 Tree.empty Tree.empty
theorem tree533_valid : tree533.Valid := ⟨row533_valid, True.intro, True.intro⟩

def tree534 : Tree := .node row534 tree533 Tree.empty
theorem tree534_valid : tree534.Valid := ⟨row534_valid, tree533_valid, True.intro⟩

def tree536 : Tree := .node row536 Tree.empty Tree.empty
theorem tree536_valid : tree536.Valid := ⟨row536_valid, True.intro, True.intro⟩

def tree535 : Tree := .node row535 tree534 tree536
theorem tree535_valid : tree535.Valid := ⟨row535_valid, tree534_valid, tree536_valid⟩

def tree538 : Tree := .node row538 Tree.empty Tree.empty
theorem tree538_valid : tree538.Valid := ⟨row538_valid, True.intro, True.intro⟩

def tree540 : Tree := .node row540 Tree.empty Tree.empty
theorem tree540_valid : tree540.Valid := ⟨row540_valid, True.intro, True.intro⟩

def tree539 : Tree := .node row539 tree538 tree540
theorem tree539_valid : tree539.Valid := ⟨row539_valid, tree538_valid, tree540_valid⟩

def tree537 : Tree := .node row537 tree535 tree539
theorem tree537_valid : tree537.Valid := ⟨row537_valid, tree535_valid, tree539_valid⟩

def tree532 : Tree := .node row532 tree527 tree537
theorem tree532_valid : tree532.Valid := ⟨row532_valid, tree527_valid, tree537_valid⟩

def tree542 : Tree := .node row542 Tree.empty Tree.empty
theorem tree542_valid : tree542.Valid := ⟨row542_valid, True.intro, True.intro⟩

def tree543 : Tree := .node row543 tree542 Tree.empty
theorem tree543_valid : tree543.Valid := ⟨row543_valid, tree542_valid, True.intro⟩

def tree545 : Tree := .node row545 Tree.empty Tree.empty
theorem tree545_valid : tree545.Valid := ⟨row545_valid, True.intro, True.intro⟩

def tree544 : Tree := .node row544 tree543 tree545
theorem tree544_valid : tree544.Valid := ⟨row544_valid, tree543_valid, tree545_valid⟩

def tree547 : Tree := .node row547 Tree.empty Tree.empty
theorem tree547_valid : tree547.Valid := ⟨row547_valid, True.intro, True.intro⟩

def tree549 : Tree := .node row549 Tree.empty Tree.empty
theorem tree549_valid : tree549.Valid := ⟨row549_valid, True.intro, True.intro⟩

def tree548 : Tree := .node row548 tree547 tree549
theorem tree548_valid : tree548.Valid := ⟨row548_valid, tree547_valid, tree549_valid⟩

def tree546 : Tree := .node row546 tree544 tree548
theorem tree546_valid : tree546.Valid := ⟨row546_valid, tree544_valid, tree548_valid⟩

def tree551 : Tree := .node row551 Tree.empty Tree.empty
theorem tree551_valid : tree551.Valid := ⟨row551_valid, True.intro, True.intro⟩

def tree552 : Tree := .node row552 tree551 Tree.empty
theorem tree552_valid : tree552.Valid := ⟨row552_valid, tree551_valid, True.intro⟩

def tree554 : Tree := .node row554 Tree.empty Tree.empty
theorem tree554_valid : tree554.Valid := ⟨row554_valid, True.intro, True.intro⟩

def tree553 : Tree := .node row553 tree552 tree554
theorem tree553_valid : tree553.Valid := ⟨row553_valid, tree552_valid, tree554_valid⟩

def tree556 : Tree := .node row556 Tree.empty Tree.empty
theorem tree556_valid : tree556.Valid := ⟨row556_valid, True.intro, True.intro⟩

def tree558 : Tree := .node row558 Tree.empty Tree.empty
theorem tree558_valid : tree558.Valid := ⟨row558_valid, True.intro, True.intro⟩

def tree557 : Tree := .node row557 tree556 tree558
theorem tree557_valid : tree557.Valid := ⟨row557_valid, tree556_valid, tree558_valid⟩

def tree555 : Tree := .node row555 tree553 tree557
theorem tree555_valid : tree555.Valid := ⟨row555_valid, tree553_valid, tree557_valid⟩

def tree550 : Tree := .node row550 tree546 tree555
theorem tree550_valid : tree550.Valid := ⟨row550_valid, tree546_valid, tree555_valid⟩

def tree541 : Tree := .node row541 tree532 tree550
theorem tree541_valid : tree541.Valid := ⟨row541_valid, tree532_valid, tree550_valid⟩

def tree560 : Tree := .node row560 Tree.empty Tree.empty
theorem tree560_valid : tree560.Valid := ⟨row560_valid, True.intro, True.intro⟩

def tree561 : Tree := .node row561 tree560 Tree.empty
theorem tree561_valid : tree561.Valid := ⟨row561_valid, tree560_valid, True.intro⟩

def tree563 : Tree := .node row563 Tree.empty Tree.empty
theorem tree563_valid : tree563.Valid := ⟨row563_valid, True.intro, True.intro⟩

def tree562 : Tree := .node row562 tree561 tree563
theorem tree562_valid : tree562.Valid := ⟨row562_valid, tree561_valid, tree563_valid⟩

def tree565 : Tree := .node row565 Tree.empty Tree.empty
theorem tree565_valid : tree565.Valid := ⟨row565_valid, True.intro, True.intro⟩

def tree566 : Tree := .node row566 tree565 Tree.empty
theorem tree566_valid : tree566.Valid := ⟨row566_valid, tree565_valid, True.intro⟩

def tree568 : Tree := .node row568 Tree.empty Tree.empty
theorem tree568_valid : tree568.Valid := ⟨row568_valid, True.intro, True.intro⟩

def tree567 : Tree := .node row567 tree566 tree568
theorem tree567_valid : tree567.Valid := ⟨row567_valid, tree566_valid, tree568_valid⟩

def tree564 : Tree := .node row564 tree562 tree567
theorem tree564_valid : tree564.Valid := ⟨row564_valid, tree562_valid, tree567_valid⟩

def tree570 : Tree := .node row570 Tree.empty Tree.empty
theorem tree570_valid : tree570.Valid := ⟨row570_valid, True.intro, True.intro⟩

def tree571 : Tree := .node row571 tree570 Tree.empty
theorem tree571_valid : tree571.Valid := ⟨row571_valid, tree570_valid, True.intro⟩

def tree573 : Tree := .node row573 Tree.empty Tree.empty
theorem tree573_valid : tree573.Valid := ⟨row573_valid, True.intro, True.intro⟩

def tree572 : Tree := .node row572 tree571 tree573
theorem tree572_valid : tree572.Valid := ⟨row572_valid, tree571_valid, tree573_valid⟩

def tree575 : Tree := .node row575 Tree.empty Tree.empty
theorem tree575_valid : tree575.Valid := ⟨row575_valid, True.intro, True.intro⟩

def tree577 : Tree := .node row577 Tree.empty Tree.empty
theorem tree577_valid : tree577.Valid := ⟨row577_valid, True.intro, True.intro⟩

def tree576 : Tree := .node row576 tree575 tree577
theorem tree576_valid : tree576.Valid := ⟨row576_valid, tree575_valid, tree577_valid⟩

def tree574 : Tree := .node row574 tree572 tree576
theorem tree574_valid : tree574.Valid := ⟨row574_valid, tree572_valid, tree576_valid⟩

def tree569 : Tree := .node row569 tree564 tree574
theorem tree569_valid : tree569.Valid := ⟨row569_valid, tree564_valid, tree574_valid⟩

def tree579 : Tree := .node row579 Tree.empty Tree.empty
theorem tree579_valid : tree579.Valid := ⟨row579_valid, True.intro, True.intro⟩

def tree580 : Tree := .node row580 tree579 Tree.empty
theorem tree580_valid : tree580.Valid := ⟨row580_valid, tree579_valid, True.intro⟩

def tree582 : Tree := .node row582 Tree.empty Tree.empty
theorem tree582_valid : tree582.Valid := ⟨row582_valid, True.intro, True.intro⟩

def tree581 : Tree := .node row581 tree580 tree582
theorem tree581_valid : tree581.Valid := ⟨row581_valid, tree580_valid, tree582_valid⟩

def tree584 : Tree := .node row584 Tree.empty Tree.empty
theorem tree584_valid : tree584.Valid := ⟨row584_valid, True.intro, True.intro⟩

def tree586 : Tree := .node row586 Tree.empty Tree.empty
theorem tree586_valid : tree586.Valid := ⟨row586_valid, True.intro, True.intro⟩

def tree585 : Tree := .node row585 tree584 tree586
theorem tree585_valid : tree585.Valid := ⟨row585_valid, tree584_valid, tree586_valid⟩

def tree583 : Tree := .node row583 tree581 tree585
theorem tree583_valid : tree583.Valid := ⟨row583_valid, tree581_valid, tree585_valid⟩

def tree588 : Tree := .node row588 Tree.empty Tree.empty
theorem tree588_valid : tree588.Valid := ⟨row588_valid, True.intro, True.intro⟩

def tree589 : Tree := .node row589 tree588 Tree.empty
theorem tree589_valid : tree589.Valid := ⟨row589_valid, tree588_valid, True.intro⟩

def tree591 : Tree := .node row591 Tree.empty Tree.empty
theorem tree591_valid : tree591.Valid := ⟨row591_valid, True.intro, True.intro⟩

def tree590 : Tree := .node row590 tree589 tree591
theorem tree590_valid : tree590.Valid := ⟨row590_valid, tree589_valid, tree591_valid⟩

def tree593 : Tree := .node row593 Tree.empty Tree.empty
theorem tree593_valid : tree593.Valid := ⟨row593_valid, True.intro, True.intro⟩

def tree595 : Tree := .node row595 Tree.empty Tree.empty
theorem tree595_valid : tree595.Valid := ⟨row595_valid, True.intro, True.intro⟩

def tree594 : Tree := .node row594 tree593 tree595
theorem tree594_valid : tree594.Valid := ⟨row594_valid, tree593_valid, tree595_valid⟩

def tree592 : Tree := .node row592 tree590 tree594
theorem tree592_valid : tree592.Valid := ⟨row592_valid, tree590_valid, tree594_valid⟩

def tree587 : Tree := .node row587 tree583 tree592
theorem tree587_valid : tree587.Valid := ⟨row587_valid, tree583_valid, tree592_valid⟩

def tree578 : Tree := .node row578 tree569 tree587
theorem tree578_valid : tree578.Valid := ⟨row578_valid, tree569_valid, tree587_valid⟩

def tree559 : Tree := .node row559 tree541 tree578
theorem tree559_valid : tree559.Valid := ⟨row559_valid, tree541_valid, tree578_valid⟩

def tree522 : Tree := .node row522 tree485 tree559
theorem tree522_valid : tree522.Valid := ⟨row522_valid, tree485_valid, tree559_valid⟩

def tree447 : Tree := .node row447 tree373 tree522
theorem tree447_valid : tree447.Valid := ⟨row447_valid, tree373_valid, tree522_valid⟩

def tree298 : Tree := .node row298 tree149 tree447
theorem tree298_valid : tree298.Valid := ⟨row298_valid, tree149_valid, tree447_valid⟩

def oracle (x y : ℕ) : Bool := search x y tree298
theorem oracle_sound (x y : ℕ) : oracle x y = true →
    ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w :=
  search_sound tree298 tree298_valid x y

end A379773.FiniteBank

namespace A379773.FiniteBox

theorem run_1_2 : fast FiniteBank.oracle 2 0 frames1 2 12 1 1 1 = true := by
  decide +kernel

theorem run_1_3 : fast FiniteBank.oracle 3 0 frames1 3 24 1 1 1 = true := by
  decide +kernel

theorem run_1_4 : fast FiniteBank.oracle 4 0 frames1 4 48 1 1 1 = true := by
  decide +kernel

theorem run_1_5 : fast FiniteBank.oracle 5 0 frames1 5 96 1 1 1 = true := by
  decide +kernel

theorem run_1_6 : fast FiniteBank.oracle 6 0 frames1 6 192 1 1 1 = true := by
  decide +kernel

theorem run_1_7 : fast FiniteBank.oracle 7 0 frames1 7 384 1 1 1 = true := by
  decide +kernel

theorem run_1_8 : fast FiniteBank.oracle 8 0 frames1 8 768 1 1 1 = true := by
  decide +kernel

theorem run_1_9 : fast FiniteBank.oracle 9 0 frames1 9 1536 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_2_2 : fast FiniteBank.oracle 2 1 frames2 2 45 1 1 1 = true := by
  decide +kernel

theorem run_2_3 : fast FiniteBank.oracle 3 1 frames2 3 135 1 1 1 = true := by
  decide +kernel

theorem run_2_4 : fast FiniteBank.oracle 4 1 frames2 4 405 1 1 1 = true := by
  decide +kernel

theorem run_2_5 : fast FiniteBank.oracle 5 1 frames2 5 1215 1 1 1 = true := by
  decide +kernel

theorem run_2_6 : fast FiniteBank.oracle 6 1 frames2 6 3645 1 1 1 = true := by
  decide +kernel

theorem run_2_7 : fast FiniteBank.oracle 7 1 frames2 7 10935 1 1 1 = true := by
  decide +kernel

theorem run_2_8 : fast FiniteBank.oracle 8 1 frames2 8 32805 1 1 1 = true := by
  decide +kernel

theorem run_2_9 : fast FiniteBank.oracle 9 1 frames2 9 98415 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_3_2 : fast FiniteBank.oracle 2 2 frames3 2 175 1 1 1 = true := by
  decide +kernel

theorem run_3_3 : fast FiniteBank.oracle 3 2 frames3 3 875 1 1 1 = true := by
  decide +kernel

theorem run_3_4 : fast FiniteBank.oracle 4 2 frames3 4 4375 1 1 1 = true := by
  decide +kernel

theorem run_3_5 : fast FiniteBank.oracle 5 2 frames3 5 21875 1 1 1 = true := by
  decide +kernel

theorem run_3_6 : fast FiniteBank.oracle 6 2 frames3 6 109375 1 1 1 = true := by
  decide +kernel

theorem run_3_7 : fast FiniteBank.oracle 7 2 frames3 7 546875 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_4_2 : fast FiniteBank.oracle 2 3 frames4 2 539 1 1 1 = true := by
  decide +kernel

theorem run_4_3 : fast FiniteBank.oracle 3 3 frames4 3 3773 1 1 1 = true := by
  decide +kernel

theorem run_4_4 : fast FiniteBank.oracle 4 3 frames4 4 26411 1 1 1 = true := by
  decide +kernel

theorem run_4_5 : fast FiniteBank.oracle 5 3 frames4 5 184877 1 1 1 = true := by
  decide +kernel

theorem run_4_6 : fast FiniteBank.oracle 6 3 frames4 6 1294139 1 1 1 = true := by
  decide +kernel

theorem run_4_7 : fast FiniteBank.oracle 7 3 frames4 7 9058973 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_5_2 : fast FiniteBank.oracle 2 4 frames5 2 1573 1 1 1 = true := by
  decide +kernel

theorem run_5_3 : fast FiniteBank.oracle 3 4 frames5 3 17303 1 1 1 = true := by
  decide +kernel

theorem run_5_4 : fast FiniteBank.oracle 4 4 frames5 4 190333 1 1 1 = true := by
  decide +kernel

theorem run_5_5 : fast FiniteBank.oracle 5 4 frames5 5 2093663 1 1 1 = true := by
  decide +kernel

theorem run_5_6 : fast FiniteBank.oracle 6 4 frames5 6 23030293 1 1 1 = true := by
  decide +kernel

theorem run_5_7 : fast FiniteBank.oracle 7 4 frames5 7 253333223 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_6_2 : fast FiniteBank.oracle 2 5 frames6 2 2873 1 1 1 = true := by
  decide +kernel

theorem run_6_3 : fast FiniteBank.oracle 3 5 frames6 3 37349 1 1 1 = true := by
  decide +kernel

theorem run_6_4 : fast FiniteBank.oracle 4 5 frames6 4 485537 1 1 1 = true := by
  decide +kernel

theorem run_6_5 : fast FiniteBank.oracle 5 5 frames6 5 6311981 1 1 1 = true := by
  decide +kernel

theorem run_6_6 : fast FiniteBank.oracle 6 5 frames6 6 82055753 1 1 1 = true := by
  decide +kernel

theorem run_6_7 : fast FiniteBank.oracle 7 5 frames6 7 1066724789 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_7_2 : fast FiniteBank.oracle 2 6 frames7 2 5491 1 1 1 = true := by
  decide +kernel

theorem run_7_3 : fast FiniteBank.oracle 3 6 frames7 3 93347 1 1 1 = true := by
  decide +kernel

theorem run_7_4 : fast FiniteBank.oracle 4 6 frames7 4 1586899 1 1 1 = true := by
  decide +kernel

theorem run_7_5 : fast FiniteBank.oracle 5 6 frames7 5 26977283 1 1 1 = true := by
  decide +kernel

theorem run_7_6 : fast FiniteBank.oracle 6 6 frames7 6 458613811 1 1 1 = true := by
  decide +kernel

theorem run_7_7 : fast FiniteBank.oracle 7 6 frames7 7 7796434787 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_8_2 : fast FiniteBank.oracle 2 7 frames8 2 8303 1 1 1 = true := by
  decide +kernel

theorem run_8_3 : fast FiniteBank.oracle 3 7 frames8 3 157757 1 1 1 = true := by
  decide +kernel

theorem run_8_4 : fast FiniteBank.oracle 4 7 frames8 4 2997383 1 1 1 = true := by
  decide +kernel

theorem run_8_5 : fast FiniteBank.oracle 5 7 frames8 5 56950277 1 1 1 = true := by
  decide +kernel

theorem run_8_6 : fast FiniteBank.oracle 6 7 frames8 6 1082055263 1 1 1 = true := by
  decide +kernel

theorem run_8_7 : fast FiniteBank.oracle 7 7 frames8 7 20559049997 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_9_2 : fast FiniteBank.oracle 2 8 frames9 2 15341 1 1 1 = true := by
  decide +kernel

theorem run_9_3 : fast FiniteBank.oracle 3 8 frames9 3 352843 1 1 1 = true := by
  decide +kernel

theorem run_9_4 : fast FiniteBank.oracle 4 8 frames9 4 8115389 1 1 1 = true := by
  decide +kernel

theorem run_9_5 : fast FiniteBank.oracle 5 8 frames9 5 186653947 1 1 1 = true := by
  decide +kernel

theorem run_9_6 : fast FiniteBank.oracle 6 8 frames9 6 4293040781 1 1 1 = true := by
  decide +kernel

theorem run_9_7 : fast FiniteBank.oracle 7 8 frames9 7 98739937963 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_10_2 : fast FiniteBank.oracle 2 9 frames10 2 26071 1 1 1 = true := by
  decide +kernel

theorem run_10_3 : fast FiniteBank.oracle 3 9 frames10 3 756059 1 1 1 = true := by
  decide +kernel

theorem run_10_4 : fast FiniteBank.oracle 4 9 frames10 4 21925711 1 1 1 = true := by
  decide +kernel

theorem run_10_5 : fast FiniteBank.oracle 5 9 frames10 5 635845619 1 1 1 = true := by
  decide +kernel

theorem run_10_6 : fast FiniteBank.oracle 6 9 frames10 6 18439522951 1 1 1 = true := by
  decide +kernel

theorem run_10_7 : fast FiniteBank.oracle 7 9 frames10 7 534746165579 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_11_2 : fast FiniteBank.oracle 2 10 frames11 2 35557 1 1 1 = true := by
  decide +kernel

theorem run_11_3 : fast FiniteBank.oracle 3 10 frames11 3 1102267 1 1 1 = true := by
  decide +kernel

theorem run_11_4 : fast FiniteBank.oracle 4 10 frames11 4 34170277 1 1 1 = true := by
  decide +kernel

theorem run_11_5 : fast FiniteBank.oracle 5 10 frames11 5 1059278587 1 1 1 = true := by
  decide +kernel

theorem run_11_6 : fast FiniteBank.oracle 6 10 frames11 6 32837636197 1 1 1 = true := by
  decide +kernel

theorem run_11_7 : fast FiniteBank.oracle 7 10 frames11 7 1017966722107 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_12_2 : fast FiniteBank.oracle 2 11 frames12 2 56129 1 1 1 = true := by
  decide +kernel

theorem run_12_3 : fast FiniteBank.oracle 3 11 frames12 3 2076773 1 1 1 = true := by
  decide +kernel

theorem run_12_4 : fast FiniteBank.oracle 4 11 frames12 4 76840601 1 1 1 = true := by
  decide +kernel

theorem run_12_5 : fast FiniteBank.oracle 5 11 frames12 5 2843102237 1 1 1 = true := by
  decide +kernel

theorem run_12_6 : fast FiniteBank.oracle 6 11 frames12 6 105194782769 1 1 1 = true := by
  decide +kernel

theorem run_12_7 : fast FiniteBank.oracle 7 11 frames12 7 3892206962453 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_13_2 : fast FiniteBank.oracle 2 12 frames13 2 72283 1 1 1 = true := by
  decide +kernel

theorem run_13_3 : fast FiniteBank.oracle 3 12 frames13 3 2963603 1 1 1 = true := by
  decide +kernel

theorem run_13_4 : fast FiniteBank.oracle 4 12 frames13 4 121507723 1 1 1 = true := by
  decide +kernel

theorem run_13_5 : fast FiniteBank.oracle 5 12 frames13 5 4981816643 1 1 1 = true := by
  decide +kernel

theorem run_13_6 : fast FiniteBank.oracle 6 12 frames13 6 204254482363 1 1 1 = true := by
  decide +kernel

theorem run_13_7 : fast FiniteBank.oracle 7 12 frames13 7 8374433776883 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_14_2 : fast FiniteBank.oracle 2 13 frames14 2 86903 1 1 1 = true := by
  decide +kernel

theorem run_14_3 : fast FiniteBank.oracle 3 13 frames14 3 3736829 1 1 1 = true := by
  decide +kernel

theorem run_14_4 : fast FiniteBank.oracle 4 13 frames14 4 160683647 1 1 1 = true := by
  decide +kernel

theorem run_14_5 : fast FiniteBank.oracle 5 13 frames14 5 6909396821 1 1 1 = true := by
  decide +kernel

theorem run_14_6 : fast FiniteBank.oracle 6 13 frames14 6 297104063303 1 1 1 = true := by
  decide +kernel

theorem run_14_7 : fast FiniteBank.oracle 7 13 frames14 7 12775474722029 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_15_2 : fast FiniteBank.oracle 2 14 frames15 2 117077 1 1 1 = true := by
  decide +kernel

theorem run_15_3 : fast FiniteBank.oracle 3 14 frames15 3 5502619 1 1 1 = true := by
  decide +kernel

theorem run_15_4 : fast FiniteBank.oracle 4 14 frames15 4 258623093 1 1 1 = true := by
  decide +kernel

theorem run_15_5 : fast FiniteBank.oracle 5 14 frames15 5 12155285371 1 1 1 = true := by
  decide +kernel

theorem run_15_6 : fast FiniteBank.oracle 6 14 frames15 6 571298412437 1 1 1 = true := by
  decide +kernel

theorem run_15_7 : fast FiniteBank.oracle 7 14 frames15 7 26851025384539 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

theorem run_16_2 : fast FiniteBank.oracle 2 15 frames16 2 165731 1 1 1 = true := by
  decide +kernel

theorem run_16_3 : fast FiniteBank.oracle 3 15 frames16 3 8783743 1 1 1 = true := by
  decide +kernel

theorem run_16_4 : fast FiniteBank.oracle 4 15 frames16 4 465538379 1 1 1 = true := by
  decide +kernel

theorem run_16_5 : fast FiniteBank.oracle 5 15 frames16 5 24673534087 1 1 1 = true := by
  decide +kernel

theorem run_16_6 : fast FiniteBank.oracle 6 15 frames16 6 1307697306611 1 1 1 = true := by
  decide +kernel

theorem run_16_7 : fast FiniteBank.oracle 7 15 frames16 7 69307957250383 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox

namespace A379773.FiniteBox

private theorem coverage_1 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 9) :
    search FiniteBank.oracle h (capBounds 1).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames1_correct]
  interval_cases h
  · exact run_1_2
  · exact run_1_3
  · exact run_1_4
  · exact run_1_5
  · exact run_1_6
  · exact run_1_7
  · exact run_1_8
  · exact run_1_9

private theorem coverage_2 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 9) :
    search FiniteBank.oracle h (capBounds 2).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames2_correct]
  interval_cases h
  · exact run_2_2
  · exact run_2_3
  · exact run_2_4
  · exact run_2_5
  · exact run_2_6
  · exact run_2_7
  · exact run_2_8
  · exact run_2_9

private theorem coverage_3 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 3).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames3_correct]
  interval_cases h
  · exact run_3_2
  · exact run_3_3
  · exact run_3_4
  · exact run_3_5
  · exact run_3_6
  · exact run_3_7

private theorem coverage_4 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 4).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames4_correct]
  interval_cases h
  · exact run_4_2
  · exact run_4_3
  · exact run_4_4
  · exact run_4_5
  · exact run_4_6
  · exact run_4_7

private theorem coverage_5 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 5).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames5_correct]
  interval_cases h
  · exact run_5_2
  · exact run_5_3
  · exact run_5_4
  · exact run_5_5
  · exact run_5_6
  · exact run_5_7

private theorem coverage_6 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 6).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames6_correct]
  interval_cases h
  · exact run_6_2
  · exact run_6_3
  · exact run_6_4
  · exact run_6_5
  · exact run_6_6
  · exact run_6_7

private theorem coverage_7 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 7).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames7_correct]
  interval_cases h
  · exact run_7_2
  · exact run_7_3
  · exact run_7_4
  · exact run_7_5
  · exact run_7_6
  · exact run_7_7

private theorem coverage_8 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 8).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames8_correct]
  interval_cases h
  · exact run_8_2
  · exact run_8_3
  · exact run_8_4
  · exact run_8_5
  · exact run_8_6
  · exact run_8_7

private theorem coverage_9 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 9).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames9_correct]
  interval_cases h
  · exact run_9_2
  · exact run_9_3
  · exact run_9_4
  · exact run_9_5
  · exact run_9_6
  · exact run_9_7

private theorem coverage_10 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 10).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames10_correct]
  interval_cases h
  · exact run_10_2
  · exact run_10_3
  · exact run_10_4
  · exact run_10_5
  · exact run_10_6
  · exact run_10_7

private theorem coverage_11 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 11).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames11_correct]
  interval_cases h
  · exact run_11_2
  · exact run_11_3
  · exact run_11_4
  · exact run_11_5
  · exact run_11_6
  · exact run_11_7

private theorem coverage_12 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 12).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames12_correct]
  interval_cases h
  · exact run_12_2
  · exact run_12_3
  · exact run_12_4
  · exact run_12_5
  · exact run_12_6
  · exact run_12_7

private theorem coverage_13 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 13).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames13_correct]
  interval_cases h
  · exact run_13_2
  · exact run_13_3
  · exact run_13_4
  · exact run_13_5
  · exact run_13_6
  · exact run_13_7

private theorem coverage_14 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 14).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames14_correct]
  interval_cases h
  · exact run_14_2
  · exact run_14_3
  · exact run_14_4
  · exact run_14_5
  · exact run_14_6
  · exact run_14_7

private theorem coverage_15 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 15).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames15_correct]
  interval_cases h
  · exact run_15_2
  · exact run_15_3
  · exact run_15_4
  · exact run_15_5
  · exact run_15_6
  · exact run_15_7

private theorem coverage_16 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 16).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames16_correct]
  interval_cases h
  · exact run_16_2
  · exact run_16_3
  · exact run_16_4
  · exact run_16_5
  · exact run_16_6
  · exact run_16_7

theorem verified_coverage (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 16) (h : ℕ)
    (hh : 2 ≤ h) (hc : h ≤ (capBounds r)[r-1]!) :
    search FiniteBank.oracle h (capBounds r).dropLast.reverse [] h = true := by
  interval_cases r
  · exact coverage_1 h hh hc
  · exact coverage_2 h hh hc
  · exact coverage_3 h hh hc
  · exact coverage_4 h hh hc
  · exact coverage_5 h hh hc
  · exact coverage_6 h hh hc
  · exact coverage_7 h hh hc
  · exact coverage_8 h hh hc
  · exact coverage_9 h hh hc
  · exact coverage_10 h hh hc
  · exact coverage_11 h hh hc
  · exact coverage_12 h hh hc
  · exact coverage_13 h hh hc
  · exact coverage_14 h hh hc
  · exact coverage_15 h hh hc
  · exact coverage_16 h hh hc

end A379773.FiniteBox

namespace A379773

theorem finite_dominated (es : List ℕ) (hs : Shape es) (hc : Capped es)
    (hlen : es.length ≤ 16) (hb : 293388480000 < value (es++[1])) : Dominated es :=
  finite_of_coverage FiniteBank.oracle FiniteBank.oracle_sound FiniteBox.verified_coverage es hs hc hlen hb

end A379773

/-! The source indexes its strict records by `Nat.nth`. The score is unbounded,
so every index selects an actual record. -/
namespace A379773
open OMA.S_oeis_a379773

theorem exists_record_score_gt (t : ℕ) : ∃ k, IsRecord k ∧ t < count k := by
  classical
  let E : List ℕ := [2*(t+3), 1]
  have had : Admissible E := by
    refine ⟨by simp [E], ?_, 2*(t+3), by simp [E], by omega⟩
    intro e he
    simp [E] at he
    rcases he with rfl|rfl <;> omega
  have he : t < score E := by simp [E,score]; omega
  obtain ⟨ha,hc⟩ := value_admissible had
  have hex : ∃ k, InA378767 k ∧ t < count k := ⟨value E, ha, hc ▸ he⟩
  obtain ⟨hx,hgt⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨hx, ?_⟩, hgt⟩
  intro j hj hA
  have hnot := Nat.find_min hex hj
  exact (le_of_not_gt (fun h => hnot ⟨hA,h⟩)).trans_lt hgt

theorem infinite_records : (Set.ofPred IsRecord).Infinite := by
  have hs : (count '' (Set.ofPred IsRecord)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro t
    obtain ⟨k,hk,hgt⟩ := exists_record_score_gt t
    exact ⟨count k, ⟨k,hk,rfl⟩, hgt⟩
  exact fun hf => hs (hf.image count)

theorem indexed_tail_of_threshold (h0 : a 69 = 293388480000)
    (h : ∀ k, 293388480000 < k → IsRecord k → InA286708 k) :
    ∀ n, 70 ≤ n → InA286708 (a n) := by
  intro n hn
  have hlt : a 69 < a n := by
    apply Nat.nth_strictMono infinite_records
    omega
  rw [h0] at hlt
  exact h _ hlt (Nat.nth_mem_of_infinite infinite_records _)

end A379773

/-!
The bounded prefix certificate here is credited to xor2k, canonical PR #113447
at 6ff3c495df1585d5683b918829c3a394b5e7ce78. It identifies the last
nonpowerful record at the boundary. The independently proved tail uses this
previously known endpoint only for the indexed corollary.
-/
namespace A379773.Prefix
open OMA.S_oeis_a379773 A379773.RecordTools

def BOUND : ℕ := 293388480000
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
def smallPrimes12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
def remPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31]

def evalPrimes (L : List ℕ) : ℕ := zipPow smallPrimes L

private lemma rad_dvd_iff {d q : ℕ} :
    rad d ∣ q ↔ ∀ p ∈ d.primeFactors, p ∣ q := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
  · intro h
    unfold rad
    exact Finset.prod_primes_dvd q (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h


private lemma smallPrimes12_gap :
    ∀ i : Fin 11, ∀ q : ℕ,
      smallPrimes12[i.1]'(by simp [smallPrimes12]; omega) < q →
      q < smallPrimes12[i.1 + 1]'(by simp [smallPrimes12]; omega) → ¬ q.Prime := by
  intro i q h1 h2
  fin_cases i <;> simp [smallPrimes12] at h1 h2 <;> interval_cases q <;> decide

private lemma prime_ge_smallPrimes12 {ps : List ℕ}
    (hsorted : ps.Pairwise (· < ·)) (hprime : ∀ p ∈ ps, p.Prime) :
    ∀ i (hi : i < ps.length) (hi12 : i < 12),
      smallPrimes12[i]'(by simp [smallPrimes12]; omega) ≤ ps[i] := by
  intro i
  induction i with
  | zero =>
    intro hi _
    have hp : ps[0].Prime := hprime ps[0] (List.getElem_mem hi)
    exact hp.two_le
  | succ j ih =>
    intro hi hi12
    have hj : j < ps.length := by omega
    have hj12 : j < 12 := by omega
    have hprev := ih hj hj12
    have hlt : ps[j] < ps[j + 1] := List.pairwise_iff_getElem.mp hsorted j (j + 1) hj hi (by omega)
    have hgt : smallPrimes12[j]'(by simp [smallPrimes12]; omega) < ps[j + 1] := lt_of_le_of_lt hprev hlt
    have hp : ps[j + 1].Prime := hprime ps[j + 1] (List.getElem_mem hi)
    by_contra hnot
    push Not at hnot
    exact smallPrimes12_gap ⟨j, by omega⟩ ps[j + 1] hgt hnot hp


private lemma primeFactors_card_le_eleven {k : ℕ} (hk : 0 < k) (hkb : k ≤ BOUND) :
    k.primeFactors.card ≤ 11 := by
  by_contra hgt
  push Not at hgt
  let ps := k.primeFactors.sort (· ≤ ·)
  have hlen : ps.length = k.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hnodup : ps.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hle_pw : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hlt_pw : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle_pw ⊢
    intro i j hi hj hij
    have hle := hle_pw i j hi hj hij
    have hne : ps[i] ≠ ps[j] := fun heq => by
      have hval : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      omega
    exact lt_of_le_of_ne hle hne
  have hprime : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have h12_le : smallPrimes12.prod ≤ (ps.take 12).prod := by
    refine list_prod_le_prod_of_le (by simp [smallPrimes12]; omega) (fun i hi1 hi2 => ?_)
    have hi12 : i < 12 := by simpa [smallPrimes12] using hi1
    simp only [List.getElem_take]
    exact prime_ge_smallPrimes12 hlt_pw hprime i (by omega) hi12
  have htake_le : (ps.take 12).prod ≤ ps.prod := by
    have hsp := List.take_append_drop 12 ps
    have hdrop_pos : 1 ≤ (ps.drop 12).prod := by
      refine List.one_le_prod (fun x hx => ?_)
      exact (hprime x (List.mem_of_mem_drop hx)).one_le
    calc (ps.take 12).prod = (ps.take 12).prod * 1 := (mul_one _).symm
      _ ≤ (ps.take 12).prod * (ps.drop 12).prod := Nat.mul_le_mul_left _ hdrop_pos
      _ = (ps.take 12 ++ ps.drop 12).prod := (List.prod_append).symm
      _ = ps.prod := by rw [hsp]
  have hps_eq_rad : ps.prod = rad k := by
    unfold rad
    rw [← Finset.prod_toList]
    have hperm : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    exact hperm.prod_eq
  have hrad_le_k : rad k ≤ k := by
    refine Nat.le_of_dvd hk ?_
    exact rad_dvd_iff.mpr (fun p hp => Nat.dvd_of_mem_primeFactors hp)
  have hval : smallPrimes12.prod = 7420738134810 := by decide
  unfold BOUND at hkb
  omega


private lemma evalPrimes_le_zipPow {ps L : List ℕ}
    (hlen : ps.length = L.length) (hL11 : L.length ≤ 11)
    (hle : ∀ i (hi : i < ps.length), smallPrimes[i]'(by simp [smallPrimes]; omega) ≤ ps[i]) :
    evalPrimes L ≤ zipPow ps L := by
  unfold evalPrimes zipPow
  refine list_prod_le_prod_of_le (by simp [smallPrimes]; omega) (fun i hi1 hi2 => ?_)
  simp only [List.getElem_zipWith]
  have hi_ps : i < ps.length := by simp at hi2; omega
  exact Nat.pow_le_pow_left (hle i hi_ps) _


private lemma smallPrimes_nodup : smallPrimes.Nodup := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma evalPrimes_props {L : List ℕ} (hL11 : L.length ≤ 11) (he1 : ∀ e ∈ L, 1 ≤ e) :
    0 < evalPrimes L ∧
    (evalPrimes L).primeFactors = (smallPrimes.take L.length).toFinset ∧
    count (evalPrimes L) = formulaCount L := by
  let ps := smallPrimes.take L.length
  have hps_len : ps.length = L.length := by simp [ps, smallPrimes]; omega
  have hps_nd : ps.Nodup := smallPrimes_nodup.sublist (List.take_sublist _ _)
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp => smallPrimes_prime p (List.mem_of_mem_take hp)
  have heq_zp : evalPrimes L = zipPow ps L := by
    unfold evalPrimes zipPow
    congr 1
    refine List.ext_getElem (by simp [ps, smallPrimes]; omega) (fun i h1 h2 => ?_)
    simp [ps]
  rw [heq_zp]
  obtain ⟨hpos, hpf, hfac⟩ := zipPow_factorization_props ps L hps_nd hps_pr hps_len he1
  refine ⟨hpos, hpf, ?_⟩
  refine count_eq_formulaCount hpos ?_
  have hperm_pf : (zipPow ps L).primeFactors.toList.Perm ps := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hps_nd).mpr (fun x => ?_)
    rw [Finset.mem_toList, hpf, List.mem_toFinset]
  have hmap_eq : ps.map (zipPow ps L).factorization = L := by
    refine List.ext_getElem (by simp [hps_len]) (fun i h1 h2 => ?_)
    simp only [List.getElem_map]
    exact hfac i (by simpa using h1)
  have hperm2 := (hperm_pf.map (zipPow ps L).factorization).symm
  rwa [hmap_eq] at hperm2

private lemma evalPrimes_inA378767 {L : List ℕ}
    (hL2 : 2 ≤ L.length) (hL11 : L.length ≤ 11) (he1 : ∀ e ∈ L, 1 ≤ e) (he0 : 3 ≤ L.head!) :
    InA378767 (evalPrimes L) := by
  rcases L with _ | ⟨e0, _ | ⟨e1, rest⟩⟩
  · simp at hL2
  · simp at hL2
  · simp only [List.head!_cons] at he0
    obtain ⟨hpos, hpf, _⟩ := evalPrimes_props hL11 he1
    have h2_mem : 2 ∈ (evalPrimes (e0 :: e1 :: rest)).primeFactors := by
      rw [hpf, List.mem_toFinset]
      simp [smallPrimes]
    have h3_mem : 3 ∈ (evalPrimes (e0 :: e1 :: rest)).primeFactors := by
      rw [hpf, List.mem_toFinset]
      simp [smallPrimes]
    constructor
    · intro hpp
      rcases hpp with ⟨p, m, hp, hm, hpm⟩
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp
      have hpf_eq : (evalPrimes (e0 :: e1 :: rest)).primeFactors = {p} := by
        rw [← hpm, Nat.primeFactors_pow p (Nat.ne_of_gt hm), hp_nat.primeFactors]
      rw [hpf_eq] at h2_mem h3_mem
      simp only [Finset.mem_singleton] at h2_mem h3_mem
      omega
    · refine ⟨2, by omega, ?_⟩
      have heval : evalPrimes (e0 :: e1 :: rest) =
          2 ^ e0 * (3 ^ e1 * zipPow remPrimes rest) := by
        simp [evalPrimes, zipPow, smallPrimes, remPrimes]
      rw [heval]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 he0) _

private lemma exists_canonical_of_inA378767 {k : ℕ} (hk : 0 < k) (hkb : k ≤ BOUND)
    (hA : InA378767 k) :
    ∃ L : List ℕ,
      2 ≤ L.length ∧ L.length ≤ 11 ∧ L.Pairwise (· ≥ ·) ∧
      (∀ e ∈ L, 1 ≤ e) ∧ 3 ≤ L.head! ∧
      evalPrimes L ≤ k ∧ count k = formulaCount L ∧
      count (evalPrimes L) = count k ∧ InA378767 (evalPrimes L) := by
  have hk_card11 : k.primeFactors.card ≤ 11 := primeFactors_card_le_eleven hk hkb
  let ps := k.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = k.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hps_nd : ps.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hps_le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hps_lt : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hps_le ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hps_le i j hi hj hij) (fun heq => by
      have hval : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hps_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      omega)
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  let es := ps.map k.factorization
  have : Std.Total (fun a b : ℕ => a ≥ b) := ⟨fun a b => Nat.le_total b a⟩
  have : IsTrans ℕ (fun a b : ℕ => a ≥ b) := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  let L := es.insertionSort (· ≥ ·)
  have hL_perm : L.Perm es := List.perm_insertionSort (· ≥ ·) es
  have hL_pw : L.Pairwise (· ≥ ·) := List.pairwise_insertionSort (· ≥ ·) es
  have hL_len : L.length = k.primeFactors.card := by
    rw [hL_perm.length_eq, List.length_map, hps_len]
  have hL_ge1 : ∀ e ∈ L, 1 ≤ e := by
    intro e he
    have he' : e ∈ es := hL_perm.subset he
    rcases List.mem_map.mp he' with ⟨p, hp, rfl⟩
    have hp_k : p ∈ k.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_k)
  have hL_ge3_ex : ∃ e ∈ L, 3 ≤ e := by
    rcases hA.2 with ⟨m, hm1, hm_dvd⟩
    obtain ⟨p, hp_pr, hp_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp3_dvd : p ^ 3 ∣ k := dvd_trans (pow_dvd_pow_of_dvd hp_m 3) hm_dvd
    have hp_fac : 3 ≤ k.factorization p := by
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp_pr (Nat.ne_of_gt hk)).mp hp3_dvd
      exact this
    have hp_k : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p (by omega)) hp3_dvd, Nat.ne_of_gt hk⟩
    have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp_k
    exact ⟨k.factorization p, hL_perm.symm.subset (List.mem_map_of_mem hp_ps), hp_fac⟩
  have hL_len2 : 2 ≤ L.length := by
    by_contra hlt2
    push Not at hlt2
    have hcard_le1 : k.primeFactors.card ≤ 1 := by omega
    rcases hL_ge3_ex with ⟨e0, he0_mem, _⟩
    have hL_ne : L ≠ [] := List.ne_nil_of_mem he0_mem
    have hcard_pos : 0 < k.primeFactors.card := by
      have := List.length_pos_of_ne_nil hL_ne; omega
    have hcard_eq1 : k.primeFactors.card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hp_mem : p ∈ k.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hk_eq : k = p ^ k.factorization p := by
      have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
      rw [Finsupp.prod] at hfac_prod
      change ∏ q ∈ k.primeFactors, q ^ k.factorization q = k at hfac_prod
      rw [hp_eq, Finset.prod_singleton] at hfac_prod
      exact hfac_prod.symm
    have hfac_pos : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    exact hA.1 ⟨p, k.factorization p, hp_pr.prime, hfac_pos, hk_eq.symm⟩
  have hL_head3 : 3 ≤ L.head! := by
    rcases L with _ | ⟨a, as⟩
    · simp at hL_len2
    · simp only [List.head!_cons]
      rcases hL_ge3_ex with ⟨e, he, h3e⟩
      rcases List.mem_cons.mp he with rfl | he_as
      · exact h3e
      · have := (List.pairwise_cons.mp hL_pw).1 e he_as
        omega
  have hzip_k : zipPow ps es = k := by
    have hzw : List.zipWith (· ^ ·) ps es = ps.map (fun p => p ^ k.factorization p) := by
      refine List.ext_getElem (by simp [es]) (fun i h1 h2 => ?_)
      simp [es]
    unfold zipPow
    rw [hzw]
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    rw [(hperm_to.map (fun p => p ^ k.factorization p)).prod_eq]
    have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
    rw [Finsupp.prod] at hfac_prod
    simpa using hfac_prod
  have heval_le : evalPrimes L ≤ k := by
    have h1 : evalPrimes L ≤ zipPow ps L := by
      refine evalPrimes_le_zipPow (by rw [hps_len, hL_len]) (by omega) (fun i hi => ?_)
      have hi12 : i < 12 := by omega
      have hge := prime_ge_smallPrimes12 hps_lt hps_pr i hi hi12
      have hsp_eq : smallPrimes[i]'(by simp [smallPrimes]; omega) =
          smallPrimes12[i]'(by simp [smallPrimes12]; omega) := by
        have hi11 : i < 11 := by omega
        interval_cases i <;> rfl
      rw [hsp_eq]
      exact hge
    have h2 : zipPow ps L ≤ zipPow ps es := zipPow_insertionSort_le es ps hps_le (by simp [es])
    omega
  have hcount_k : count k = formulaCount L := by
    refine count_eq_formulaCount hk ?_
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    exact hL_perm.trans (hperm_to.map k.factorization)
  have hL11 : L.length ≤ 11 := by omega
  obtain ⟨_, _, hcount_eval⟩ := evalPrimes_props hL11 hL_ge1
  have hinA_eval : InA378767 (evalPrimes L) := evalPrimes_inA378767 hL_len2 hL11 hL_ge1 hL_head3
  exact ⟨L, hL_len2, hL11, hL_pw, hL_ge1, hL_head3, heval_le, hcount_k,
    by rw [hcount_eval, hcount_k], hinA_eval⟩

/-! ### Part 3: Record table, balanced BST, and kernel-verified DFS -/

inductive RTree where
  | leaf : RTree
  | node (v c : ℕ) (l r : RTree) : RTree

def recordTree : RTree :=
  (.node 95256000 98
  (.node 622080 30
    (.node 17280 13
      (.node 2160 6
        (.node 384 3
          (.node 96 2
            (.node 24 1 .leaf .leaf)
            .leaf)
          (.node 1080 5 .leaf .leaf))
        (.node 8640 10
          (.node 4320 9 .leaf .leaf)
          (.node 12960 11 .leaf .leaf)))
      (.node 108000 19
        (.node 69120 17
          (.node 38880 16
            (.node 34560 14 .leaf .leaf)
            .leaf)
          (.node 77760 18 .leaf .leaf))
        (.node 311040 25
          (.node 155520 23 .leaf .leaf)
          (.node 432000 26 .leaf .leaf))))
    (.node 12096000 61
      (.node 4536000 48
        (.node 2268000 42
          (.node 1512000 38
            (.node 756000 33 .leaf .leaf)
            .leaf)
          (.node 3024000 47 .leaf .leaf))
        (.node 6804000 57
          (.node 5292000 52 .leaf .leaf)
          (.node 9072000 60 .leaf .leaf)))
      (.node 47628000 86
        (.node 21168000 73
          (.node 13608000 66 .leaf .leaf)
          (.node 27216000 81 .leaf .leaf))
        (.node 74088000 93
          (.node 54432000 90 .leaf .leaf)
          (.node 81648000 94 .leaf .leaf)))))
  (.node 9779616000 228
    (.node 666792000 148
      (.node 333396000 129
        (.node 190512000 120
          (.node 148176000 112
            (.node 108864000 105 .leaf .leaf)
            .leaf)
          (.node 296352000 124 .leaf .leaf))
        (.node 444528000 138
          (.node 381024000 132 .leaf .leaf)
          (.node 592704000 143 .leaf .leaf)))
      (.node 2667168000 196
        (.node 1185408000 155
          (.node 762048000 154 .leaf .leaf)
          (.node 1333584000 177 .leaf .leaf))
        (.node 4889808000 204
          (.node 4000752000 203 .leaf .leaf)
          (.node 5334336000 225 .leaf .leaf))))
    (.node 58677696000 345
      (.node 23051952000 282
        (.node 17929296000 269
          (.node 14669424000 267
            (.node 10668672000 244 .leaf .leaf)
            .leaf)
          (.node 21337344000 273 .leaf .leaf))
        (.node 40340916000 318
          (.node 29338848000 300 .leaf .leaf)
          (.node 53787888000 342 .leaf .leaf)))
      (.node 107575776000 380
        (.node 73347120000 348
          (.node 71717184000 346 .leaf .leaf)
          (.node 80681832000 370 .leaf .leaf))
        (.node 161363664000 444
          (.node 146694240000 390 .leaf .leaf)
          (.node 293388480000 450 .leaf .leaf))))))

def recordExps : List (List ℕ) := [
  [3, 1],
  [5, 1],
  [7, 1],
  [3, 3, 1],
  [4, 3, 1],
  [5, 3, 1],
  [6, 3, 1],
  [5, 4, 1],
  [7, 3, 1],
  [8, 3, 1],
  [5, 5, 1],
  [9, 3, 1],
  [6, 5, 1],
  [5, 3, 3],
  [7, 5, 1],
  [8, 5, 1],
  [7, 3, 3],
  [9, 5, 1],
  [5, 3, 3, 1],
  [6, 3, 3, 1],
  [5, 4, 3, 1],
  [7, 3, 3, 1],
  [6, 4, 3, 1],
  [5, 3, 3, 2],
  [5, 5, 3, 1],
  [7, 4, 3, 1],
  [9, 3, 3, 1],
  [6, 5, 3, 1],
  [7, 3, 3, 2],
  [7, 5, 3, 1],
  [5, 5, 3, 2],
  [8, 5, 3, 1],
  [6, 3, 3, 3],
  [7, 6, 3, 1],
  [6, 5, 3, 2],
  [9, 5, 3, 1],
  [7, 3, 3, 3],
  [7, 5, 3, 2],
  [8, 3, 3, 3],
  [5, 5, 3, 3],
  [8, 5, 3, 2],
  [7, 4, 3, 3],
  [9, 3, 3, 3],
  [6, 5, 3, 3],
  [9, 5, 3, 2],
  [10, 3, 3, 3],
  [7, 5, 3, 3],
  [8, 5, 3, 3],
  [7, 6, 3, 3],
  [7, 4, 3, 3, 1],
  [9, 5, 3, 3],
  [8, 4, 3, 3, 1],
  [10, 5, 3, 3],
  [7, 5, 3, 3, 1],
  [7, 3, 3, 3, 2],
  [11, 5, 3, 3],
  [7, 5, 3, 2, 2],
  [8, 5, 3, 3, 1],
  [5, 5, 3, 3, 2],
  [7, 4, 3, 3, 2],
  [9, 5, 3, 3, 1],
  [9, 3, 3, 3, 2],
  [7, 5, 4, 3, 1],
  [6, 5, 3, 3, 2],
  [8, 4, 3, 3, 2],
  [8, 5, 4, 3, 1],
  [7, 5, 3, 3, 2],
  [9, 5, 4, 3, 1]
]

def rtreeDom (t : RTree) (v c : ℕ) : Bool :=
  match t with
  | .leaf => false
  | .node rv rc l r =>
    if Nat.ble rv v then
      Nat.ble c rc || rtreeDom r v c
    else
      rtreeDom l v c

def rtreeToList : RTree → List (ℕ × ℕ)
  | .leaf => []
  | .node rv rc l r => rtreeToList l ++ [(rv, rc)] ++ rtreeToList r

private lemma rtreeDom_sound (t : RTree) (v c : ℕ) (h : rtreeDom t v c = true) :
    ∃ p ∈ rtreeToList t, p.1 ≤ v ∧ c ≤ p.2 := by
  induction t with
  | leaf => simp [rtreeDom] at h
  | node rv rc l r ihl ihr =>
    simp only [rtreeDom] at h
    split at h
    · rename_i hble
      have hrv : rv ≤ v := Nat.le_of_ble_eq_true hble
      simp only [Bool.or_eq_true] at h
      rcases h with hcrc | hr
      · refine ⟨(rv, rc), ?_, hrv, Nat.le_of_ble_eq_true hcrc⟩
        simp [rtreeToList]
      · obtain ⟨p, hp, h1, h2⟩ := ihr hr
        exact ⟨p, by simp [rtreeToList, hp], h1, h2⟩
    · obtain ⟨p, hp, h1, h2⟩ := ihl h
      exact ⟨p, by simp [rtreeToList, hp], h1, h2⟩

def checkLoop (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (p : ℕ) (rem : ℕ) (curVal p1 p2 p3 p4 e pe : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let nv := curVal * pe
    if Nat.ble nv BOUND then
      f e nv (p1 * e) (p2 * (e / 2)) (p3 * (e - 1)) (p4 * (e / 2 + 1)) &&
      checkLoop f p rem' curVal p1 p2 p3 p4 (e + 1) (pe * p)
    else true

def checkTail (ps : List ℕ) (maxE curVal p1 p2 p3 p4 : ℕ) : Bool :=
  rtreeDom recordTree curVal (p1 + p2 - p3 - p4) &&
  match ps with
  | [] => true
  | p :: ps' => checkLoop (checkTail ps') p maxE curVal p1 p2 p3 p4 1 p

def checkE1 (rem : ℕ) (v0 p1 p2 p3 p4 e1 p3e : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let nv := v0 * p3e
    if Nat.ble nv BOUND then
      checkTail remPrimes e1 nv (p1 * e1) (p2 * (e1 / 2)) (p3 * (e1 - 1)) (p4 * (e1 / 2 + 1)) &&
      checkE1 rem' v0 p1 p2 p3 p4 (e1 + 1) (p3e * 3)
    else true

def checkE0 (rem : ℕ) (e0 p2e : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    checkE1 e0 p2e e0 (e0 / 2) (e0 - 1) (e0 / 2 + 1) 1 3 &&
    checkE0 rem' (e0 + 1) (p2e * 2)

def checkAll : Bool := checkE0 34 3 8

private theorem checkAll_eq_true : checkAll = true := rfl

private theorem recordExps_tree_eq :
    recordExps.map (fun R => (evalPrimes R, formulaCount R)) = rtreeToList recordTree := by
  decide

private theorem recordExps_len : recordExps.length = 68 := by decide

private theorem recordExps_vals_strict :
    (recordExps.map evalPrimes).Pairwise (· < ·) := by decide

private theorem recordExps_counts_strict :
    (recordExps.map formulaCount).Pairwise (· < ·) := by decide

private theorem recordExps_valid :
    recordExps.all (fun R =>
      Nat.ble 2 R.length && Nat.ble R.length 11 && R.all (fun e => Nat.ble 1 e) &&
      Nat.ble 3 R.head!) = true := by decide

private theorem recordExps_last :
    recordExps.getLast (by decide : recordExps ≠ []) = [9, 5, 4, 3, 1] := by decide

private theorem recordExps_head_count :
    1 ≤ formulaCount (recordExps.head (by decide : recordExps ≠ [])) := by decide

private theorem evalPrimes_last_eq : evalPrimes [9, 5, 4, 3, 1] = BOUND := by decide

private lemma checkLoop_sound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (p : ℕ) (hp : 1 ≤ p) :
    ∀ (rem curVal p1 p2 p3 p4 e0 : ℕ),
      checkLoop f p rem curVal p1 p2 p3 p4 e0 (p ^ e0) = true →
      ∀ e, e0 ≤ e → e < e0 + rem → curVal * p ^ e ≤ BOUND →
        f e (curVal * p ^ e) (p1 * e) (p2 * (e / 2)) (p3 * (e - 1)) (p4 * (e / 2 + 1)) = true
  | 0, _, _, _, _, _, _, _, _, h1, h2, _ => by omega
  | rem' + 1, curVal, p1, p2, p3, p4, e0, hloop, e, hge, hlt, hbd => by
    simp only [checkLoop] at hloop
    split at hloop
    · rename_i hble
      simp only [Bool.and_eq_true] at hloop
      by_cases heq : e = e0
      · subst heq; exact hloop.1
      · have hpow : p ^ e0 * p = p ^ (e0 + 1) := by rw [pow_succ]
        rw [hpow] at hloop
        exact checkLoop_sound f p hp rem' curVal p1 p2 p3 p4 (e0 + 1) hloop.2 e
          (by omega) (by omega) hbd
    · rename_i hnot
      have hgt : BOUND < curVal * p ^ e0 := by
        have hfb : Nat.ble (curVal * p ^ e0) BOUND = false := Bool.eq_false_iff.mpr hnot
        exact Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at hfb; cases hfb)
      have hmono : curVal * p ^ e0 ≤ curVal * p ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hge)
      omega

private lemma checkTail_sound :
    ∀ (ps : List ℕ), (∀ p ∈ ps, 1 ≤ p) →
      ∀ (maxE curVal p1 p2 p3 p4 : ℕ),
        checkTail ps maxE curVal p1 p2 p3 p4 = true →
        ∀ (rest : List ℕ), rest.length ≤ ps.length → rest.Pairwise (· ≥ ·) →
          (∀ e ∈ rest, 1 ≤ e ∧ e ≤ maxE) →
          curVal * zipPow ps rest ≤ BOUND →
          rtreeDom recordTree (curVal * zipPow ps rest)
            (p1 * rest.prod + p2 * (rest.map (· / 2)).prod -
             p3 * (rest.map (· - 1)).prod - p4 * (rest.map (fun e => e / 2 + 1)).prod) = true
  | ps, hps1, maxE, curVal, p1, p2, p3, p4, htail, [], _, _, _, _ => by
    simp only [zipPow, List.zipWith_nil_right, List.prod_nil, mul_one, List.map_nil]
    unfold checkTail at htail
    simp only [Bool.and_eq_true] at htail
    exact htail.1
  | [], _, _, _, _, _, _, _, _, _ :: _, hlen, _, _, _ => by simp at hlen
  | p :: ps', hps1, maxE, curVal, p1, p2, p3, p4, htail, e :: rest', hlen, hpw, hbounds, hbd => by
    simp only [checkTail, Bool.and_eq_true] at htail
    have hp1 : 1 ≤ p := hps1 p (List.mem_cons_self ..)
    have hps1' : ∀ q ∈ ps', 1 ≤ q := fun q hq => hps1 q (List.mem_cons_of_mem p hq)
    have he_b := hbounds e (List.mem_cons_self ..)
    have hzip_pos : 1 ≤ zipPow ps' rest' := by
      unfold zipPow
      refine List.one_le_prod (fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_zipWith]
      have hq : ps'[i]'(by simp at hi; omega) ∈ ps' := List.getElem_mem _
      exact Nat.one_le_pow _ _ (hps1' _ hq)
    have hbd_step : curVal * p ^ e ≤ BOUND := by
      have h1 : curVal * zipPow (p :: ps') (e :: rest') = curVal * p ^ e * zipPow ps' rest' := by
        simp [zipPow, mul_assoc]
      have h2 : curVal * p ^ e ≤ curVal * p ^ e * zipPow ps' rest' :=
        Nat.le_mul_of_pos_right _ hzip_pos
      omega
    have hloop := checkLoop_sound (checkTail ps') p hp1 maxE curVal p1 p2 p3 p4 1
      (by simpa [pow_one] using htail.2) e he_b.1 (by omega) hbd_step
    have hpw' : rest'.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpw).2
    have hbounds' : ∀ x ∈ rest', 1 ≤ x ∧ x ≤ e := fun x hx =>
      ⟨(hbounds x (List.mem_cons_of_mem e hx)).1, (List.pairwise_cons.mp hpw).1 x hx⟩
    have hbd' : (curVal * p ^ e) * zipPow ps' rest' ≤ BOUND := by
      simpa [zipPow, mul_assoc] using hbd
    have ih := checkTail_sound ps' hps1' e (curVal * p ^ e)
      (p1 * e) (p2 * (e / 2)) (p3 * (e - 1)) (p4 * (e / 2 + 1)) hloop rest'
      (by simpa using hlen) hpw' hbounds' hbd'
    have hval_eq : (curVal * p ^ e) * zipPow ps' rest' = curVal * zipPow (p :: ps') (e :: rest') := by
      simp [zipPow, mul_assoc]
    have hprod_eq :
        p1 * e * rest'.prod + p2 * (e / 2) * (rest'.map (· / 2)).prod -
          p3 * (e - 1) * (rest'.map (· - 1)).prod -
          p4 * (e / 2 + 1) * (rest'.map (fun x => x / 2 + 1)).prod =
        p1 * (e :: rest').prod + p2 * ((e :: rest').map (· / 2)).prod -
          p3 * ((e :: rest').map (· - 1)).prod -
          p4 * ((e :: rest').map (fun x => x / 2 + 1)).prod := by
      simp [List.prod_cons, mul_assoc]
    rw [hval_eq, hprod_eq] at ih
    exact ih

private lemma checkE1_sound :
    ∀ (rem v0 p1 p2 p3 p4 e1_0 : ℕ),
      checkE1 rem v0 p1 p2 p3 p4 e1_0 (3 ^ e1_0) = true →
      ∀ e1, e1_0 ≤ e1 → e1 < e1_0 + rem → v0 * 3 ^ e1 ≤ BOUND →
        checkTail remPrimes e1 (v0 * 3 ^ e1)
          (p1 * e1) (p2 * (e1 / 2)) (p3 * (e1 - 1)) (p4 * (e1 / 2 + 1)) = true
  | 0, _, _, _, _, _, _, _, _, h1, h2, _ => by omega
  | rem' + 1, v0, p1, p2, p3, p4, e1_0, hcheck, e1, hge, hlt, hbd => by
    simp only [checkE1] at hcheck
    split at hcheck
    · rename_i hble
      simp only [Bool.and_eq_true] at hcheck
      by_cases heq : e1 = e1_0
      · subst heq; exact hcheck.1
      · have hpow : 3 ^ e1_0 * 3 = 3 ^ (e1_0 + 1) := by rw [pow_succ]
        rw [hpow] at hcheck
        exact checkE1_sound rem' v0 p1 p2 p3 p4 (e1_0 + 1) hcheck.2 e1
          (by omega) (by omega) hbd
    · rename_i hnot
      have hgt : BOUND < v0 * 3 ^ e1_0 := by
        have hfb : Nat.ble (v0 * 3 ^ e1_0) BOUND = false := Bool.eq_false_iff.mpr hnot
        exact Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at hfb; cases hfb)
      have hmono : v0 * 3 ^ e1_0 ≤ v0 * 3 ^ e1 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hge)
      omega

private lemma checkE0_sound :
    ∀ (rem e0_0 : ℕ),
      checkE0 rem e0_0 (2 ^ e0_0) = true →
      ∀ e0, e0_0 ≤ e0 → e0 < e0_0 + rem →
        checkE1 e0 (2 ^ e0) e0 (e0 / 2) (e0 - 1) (e0 / 2 + 1) 1 3 = true
  | 0, _, _, _, h1, h2 => by omega
  | rem' + 1, e0_0, hcheck, e0, hge, hlt => by
    simp only [checkE0, Bool.and_eq_true] at hcheck
    by_cases heq : e0 = e0_0
    · subst heq; exact hcheck.1
    · have hpow : 2 ^ e0_0 * 2 = 2 ^ (e0_0 + 1) := by rw [pow_succ]
      rw [hpow] at hcheck
      exact checkE0_sound rem' (e0_0 + 1) hcheck.2 e0 (by omega) (by omega)

private lemma canonical_dominated {L : List ℕ}
    (hL2 : 2 ≤ L.length) (hL11 : L.length ≤ 11) (hLpw : L.Pairwise (· ≥ ·))
    (he1 : ∀ e ∈ L, 1 ≤ e) (he0 : 3 ≤ L.head!) (hbd : evalPrimes L ≤ BOUND) :
    ∃ R ∈ recordExps, evalPrimes R ≤ evalPrimes L ∧ formulaCount L ≤ formulaCount R := by
  rcases L with _ | ⟨e0, _ | ⟨e1, rest⟩⟩
  · simp at hL2
  · simp at hL2
  · simp only [List.head!_cons] at he0
    have hrem1 : ∀ p ∈ remPrimes, 1 ≤ p := by decide
    have hzip_pos : 1 ≤ zipPow remPrimes rest := by
      unfold zipPow
      refine List.one_le_prod (fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_zipWith]
      exact Nat.one_le_pow _ _ (hrem1 _ (List.getElem_mem _))
    have he1_ge1 : 1 ≤ e1 := he1 e1 (by simp)
    have he1_le : e1 ≤ e0 := (List.pairwise_cons.mp hLpw).1 e1 (List.mem_cons_self ..)
    have heval_eq : evalPrimes (e0 :: e1 :: rest) = (2 ^ e0 * 3 ^ e1) * zipPow remPrimes rest := by
      simp [evalPrimes, zipPow, smallPrimes, remPrimes, mul_assoc]
    have hbd_e1 : 2 ^ e0 * 3 ^ e1 ≤ BOUND := by
      have h1 : 2 ^ e0 * 3 ^ e1 ≤ (2 ^ e0 * 3 ^ e1) * zipPow remPrimes rest :=
        Nat.le_mul_of_pos_right _ hzip_pos
      omega
    have he0_lt37 : e0 < 37 := by
      by_contra hge37
      push Not at hge37
      have hpow2 : 2 ^ 37 ≤ 2 ^ e0 := Nat.pow_le_pow_right (by omega) hge37
      have hpow3 : 3 ≤ 3 ^ e1 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 3) he1_ge1
      have hmul : 2 ^ 37 * 3 ≤ 2 ^ e0 * 3 ^ e1 := Nat.mul_le_mul hpow2 hpow3
      unfold BOUND at hbd_e1
      omega
    have hE0 := checkE0_sound 34 3 (by simpa [checkAll] using checkAll_eq_true) e0 he0 (by omega)
    have hE1 := checkE1_sound e0 (2 ^ e0) e0 (e0 / 2) (e0 - 1) (e0 / 2 + 1) 1
      (by simpa [pow_one] using hE0) e1 he1_ge1 (by omega) hbd_e1
    have hrest_pw : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2
    have hrest_b : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ e1 := fun x hx =>
      ⟨he1 x (by simp [hx]), (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).1 x hx⟩
    have hrest_len : rest.length ≤ remPrimes.length := by
      simp [remPrimes] at hL11 ⊢; omega
    have hdom := checkTail_sound remPrimes hrem1 e1 (2 ^ e0 * 3 ^ e1)
      (e0 * e1) (e0 / 2 * (e1 / 2)) ((e0 - 1) * (e1 - 1)) ((e0 / 2 + 1) * (e1 / 2 + 1))
      hE1 rest hrest_len hrest_pw hrest_b (by rw [← heval_eq]; exact hbd)
    have hfc_eq :
        e0 * e1 * rest.prod + e0 / 2 * (e1 / 2) * (rest.map (· / 2)).prod -
          (e0 - 1) * (e1 - 1) * (rest.map (· - 1)).prod -
          (e0 / 2 + 1) * (e1 / 2 + 1) * (rest.map (fun x => x / 2 + 1)).prod =
        formulaCount (e0 :: e1 :: rest) := by
      simp [formulaCount, List.prod_cons, mul_assoc]
    rw [← heval_eq, hfc_eq] at hdom
    obtain ⟨p, hp_mem, hp1, hp2⟩ := rtreeDom_sound recordTree _ _ hdom
    rw [← recordExps_tree_eq] at hp_mem
    rcases List.mem_map.mp hp_mem with ⟨R, hR, rfl⟩
    exact ⟨R, hR, hp1, hp2⟩

/-! ### Part 4: Exact characterization of `IsRecord` up to `BOUND` and disproof -/

private lemma recordExps_mem_props {R : List ℕ} (hR : R ∈ recordExps) :
    InA378767 (evalPrimes R) ∧ count (evalPrimes R) = formulaCount R := by
  have hall := List.all_eq_true.mp recordExps_valid R hR
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨h2, h11⟩, he1b⟩, h3⟩
  have hL2 : 2 ≤ R.length := Nat.le_of_ble_eq_true h2
  have hL11 : R.length ≤ 11 := Nat.le_of_ble_eq_true h11
  have he1 : ∀ e ∈ R, 1 ≤ e := fun e he => Nat.le_of_ble_eq_true (List.all_eq_true.mp he1b e he)
  have he0 : 3 ≤ R.head! := Nat.le_of_ble_eq_true h3
  exact ⟨evalPrimes_inA378767 hL2 hL11 he1 he0, (evalPrimes_props hL11 he1).2.2⟩

private lemma recordExps_lt_count_of_lt_val {R1 R2 : List ℕ}
    (hR1 : R1 ∈ recordExps) (hR2 : R2 ∈ recordExps)
    (hlt : evalPrimes R1 < evalPrimes R2) :
    formulaCount R1 < formulaCount R2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR2
  have hij : i < j := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hji
    · exact lt_irrefl _ hlt
    · have hgt := List.pairwise_iff_getElem.mp recordExps_vals_strict j i
        (by simpa using hj) (by simpa using hi) hji
      simp only [List.getElem_map] at hgt
      omega
  have hc := List.pairwise_iff_getElem.mp recordExps_counts_strict i j
    (by simpa using hi) (by simpa using hj) hij
  simpa using hc

private lemma recordExps_le_BOUND {R : List ℕ} (hR : R ∈ recordExps) :
    evalPrimes R ≤ BOUND := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
  have hlen := recordExps_len
  have hlast : recordExps[67]'(by omega) = [9, 5, 4, 3, 1] := by
    have := recordExps_last
    rw [List.getLast_eq_getElem] at this
    simpa [hlen] using this
  by_cases hi67 : i = 67
  · subst hi67; rw [hlast, evalPrimes_last_eq]
  · have hlt := List.pairwise_iff_getElem.mp recordExps_vals_strict i 67
      (by simpa using hi) (by simp [hlen]) (by omega)
    simp only [List.getElem_map] at hlt
    rw [hlast, evalPrimes_last_eq] at hlt
    exact le_of_lt hlt

private lemma recordExps_count_pos {R : List ℕ} (hR : R ∈ recordExps) :
    0 < formulaCount R := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
  have h0 : 1 ≤ formulaCount (recordExps[0]'(by rw [recordExps_len]; omega)) := by
    simpa [List.head_eq_getElem] using recordExps_head_count
  by_cases hi0 : i = 0
  · subst hi0; omega
  · have hlt := List.pairwise_iff_getElem.mp recordExps_counts_strict 0 i
      (by simp [recordExps_len]) (by simpa using hi) (by omega)
    simp only [List.getElem_map] at hlt
    omega

private lemma isRecord_zero : IsRecord 0 := by
  refine ⟨⟨?_, ⟨2, by omega, dvd_zero _⟩⟩, fun j hj _ => by omega⟩
  rintro ⟨p, m, hp, _, hpm⟩
  exact pow_ne_zero m (Nat.prime_iff.mpr hp).ne_zero hpm

private lemma count_zero : count 0 = 0 := by
  simp [count]

private lemma isRecord_of_mem_recordExps {R : List ℕ} (hR : R ∈ recordExps) :
    IsRecord (evalPrimes R) := by
  obtain ⟨hInA, hcnt⟩ := recordExps_mem_props hR
  refine ⟨hInA, fun j hj hAj => ?_⟩
  rw [hcnt]
  by_cases hj0 : j = 0
  · subst hj0
    rw [count_zero]
    exact recordExps_count_pos hR
  · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    have hj_bd : j ≤ BOUND := le_trans (le_of_lt hj) (recordExps_le_BOUND hR)
    obtain ⟨L, hL2, hL11, hLpw, he1, he0, heval_le, hcnt_j, _, _⟩ :=
      exists_canonical_of_inA378767 hj_pos hj_bd hAj
    obtain ⟨R', hR', hR'v, hR'c⟩ :=
      canonical_dominated hL2 hL11 hLpw he1 he0 (le_trans heval_le hj_bd)
    have hlt_v : evalPrimes R' < evalPrimes R := lt_of_le_of_lt (le_trans hR'v heval_le) hj
    have hlt_c : formulaCount R' < formulaCount R := recordExps_lt_count_of_lt_val hR' hR hlt_v
    omega

private lemma mem_recordExps_of_isRecord {k : ℕ} (hk : 0 < k) (hkb : k ≤ BOUND)
    (hrec : IsRecord k) : k ∈ recordExps.map evalPrimes := by
  obtain ⟨L, hL2, hL11, hLpw, he1, he0, heval_le, hcnt_k, hcnt_eval, hInA_eval⟩ :=
    exists_canonical_of_inA378767 hk hkb hrec.1
  have hk_eq : k = evalPrimes L := by
    by_contra hne
    have hlt : evalPrimes L < k := lt_of_le_of_ne heval_le (Ne.symm hne)
    have := hrec.2 (evalPrimes L) hlt hInA_eval
    omega
  obtain ⟨R, hR, hRv, hRc⟩ := canonical_dominated hL2 hL11 hLpw he1 he0 (hk_eq ▸ hkb)
  obtain ⟨hInA_R, hcnt_R⟩ := recordExps_mem_props hR
  have hRv_eq : evalPrimes R = k := by
    by_contra hne
    have hlt : evalPrimes R < k := lt_of_le_of_ne (hk_eq ▸ hRv) hne
    have hstrict := hrec.2 (evalPrimes R) hlt hInA_R
    rw [hcnt_R, hcnt_k] at hstrict
    omega
  exact List.mem_map.mpr ⟨R, hR, hRv_eq⟩

private def recordsBelowBound : List ℕ := 0 :: (recordExps.dropLast.map evalPrimes)

private theorem recordsBelowBound_nodup : recordsBelowBound.Nodup := by decide
private theorem recordsBelowBound_len : recordsBelowBound.length = 68 := by decide
private theorem recordsBelowBound_lt :
    recordsBelowBound.all (fun x => Nat.ble x (BOUND - 1)) = true := by decide

private theorem isRecord_BOUND : IsRecord BOUND := by
  have hmem : [9, 5, 4, 3, 1] ∈ recordExps := by
    rw [← recordExps_last]; exact List.getLast_mem _
  rw [← evalPrimes_last_eq]
  exact isRecord_of_mem_recordExps hmem

theorem a_69_eq_BOUND : a 69 = BOUND := by
  classical
  have hcount : Nat.count IsRecord BOUND = 68 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range BOUND).filter IsRecord = recordsBelowBound.toFinset := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hk_lt, hrec⟩
        by_cases hk0 : k = 0
        · subst hk0; simp [recordsBelowBound]
        · have hmem := mem_recordExps_of_isRecord (Nat.pos_of_ne_zero hk0) (le_of_lt hk_lt) hrec
          rcases List.mem_map.mp hmem with ⟨R, hR, rfl⟩
          have hne_last : R ≠ recordExps.getLast (by decide : recordExps ≠ []) := by
            intro heq
            rw [heq, recordExps_last, evalPrimes_last_eq] at hk_lt
            exact lt_irrefl _ hk_lt
          have hmem_dl : R ∈ recordExps.dropLast := by
            have hsp := List.dropLast_append_getLast (by decide : recordExps ≠ [])
            rw [← hsp] at hR
            rcases List.mem_append.mp hR with h1 | h2
            · exact h1
            · simp only [List.mem_singleton] at h2
              exact (hne_last h2).elim
          exact List.mem_cons_of_mem 0 (List.mem_map_of_mem hmem_dl)
      · intro hk_mem
        have hk_lt : k < BOUND := by
          have hble := List.all_eq_true.mp recordsBelowBound_lt k hk_mem
          have hle := Nat.le_of_ble_eq_true hble
          unfold BOUND at hle ⊢
          omega
        refine ⟨hk_lt, ?_⟩
        rcases List.mem_cons.mp hk_mem with rfl | hk_tail
        · exact isRecord_zero
        · rcases List.mem_map.mp hk_tail with ⟨R, hR, rfl⟩
          exact isRecord_of_mem_recordExps (List.dropLast_subset _ hR)
    rw [hset, List.toFinset_card_of_nodup recordsBelowBound_nodup, recordsBelowBound_len]
  unfold a
  change Nat.nth IsRecord 68 = BOUND
  rw [← hcount]
  exact Nat.nth_count isRecord_BOUND


end A379773.Prefix

/-! The corrected infinite tail of the original divisor-pair record sequence.
The literal original threshold was already disproved by xor2k (PR 113447).
The credited finite prefix identifies the sharp endpoint; the new proof below
excludes every larger counterexample, without a search cutoff. -/
namespace A379773

theorem corrected_tail : ∀ k : ℕ, 293388480000 < k →
    OMA.S_oeis_a379773.IsRecord k → OMA.S_oeis_a379773.InA286708 k := by
  intro k hb hr
  by_contra hn
  obtain ⟨es, hs, hv, hd⟩ := source_counterexample k hb hr hn
  have hc := capped_of_not_dominated es hs hd
  by_cases hlarge : 17 ≤ es.length
  · exact hd (large_dominated es hs hc hlarge)
  · have hsmall : es.length ≤ 16 := by omega
    apply hd (finite_dominated es hs hc hsmall ?_)
    simpa only [hv] using hb

theorem corrected_indexed_tail : ∀ n : ℕ, 70 ≤ n →
    OMA.S_oeis_a379773.InA286708 (OMA.S_oeis_a379773.a n) :=
  indexed_tail_of_threshold Prefix.a_69_eq_BOUND corrected_tail

theorem sharp_boundary_record : OMA.S_oeis_a379773.IsRecord 293388480000 := by
  have h := Nat.nth_mem_of_infinite infinite_records 68
  change OMA.S_oeis_a379773.IsRecord (OMA.S_oeis_a379773.a 69) at h
  simpa only [Prefix.a_69_eq_BOUND, Prefix.BOUND] using h

theorem sharp_boundary_not_powerful : ¬ OMA.S_oeis_a379773.InA286708 293388480000 := by
  intro h
  have h121 := h.2.2 11 (by norm_num) (by norm_num)
  norm_num at h121

end A379773
