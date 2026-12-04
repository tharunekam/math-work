import SevenHigh
import SevenModThreePotential
import SevenReservedTail
import SevenMersenneTail
import SevenSeedBudget

/-!
Sharper high-binary exponent-seven search, using the mod-three path
potential. The base search and certificate traversal are adapted from
SevenHigh, which credits @nocluetoday's exponent-five PR #52334;
that source and its exponent-five scope are left unchanged.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenModThreePotential

namespace SevenHighStrong

def threeCapacity (X : List ℕ) : ℕ :=
  if X.any seedResidues then ledgerLeft X else ledgerLeft X - 1

def threeMass (X : List ℕ) (w : ℕ) : ℚ :=
  threeWeight w ^ threeCapacity X

theorem threeMass_nonneg (X : List ℕ) {w : ℕ} (hw : 2 ≤ w) :
    0 ≤ threeMass X w :=
  pow_nonneg (zero_le_one.trans (threeWeight_one hw)) _

theorem seed_not_three_bottom {P : Finset ℕ} {m r : ℕ}
    (C : Ctx P m) (hrP : r ∈ P) (hmod : r % 2097152 = 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ r + 1 → c = 3) : False := by
  obtain ⟨i, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq
    (Nat.succ_ne_zero r) honly
  change r + 1 = 2 ^ i * 3 ^ j at heq
  have hj : j ≤ 7 := by
    by_contra hlarge
    have h8 : 8 ≤ j := by clear * - hlarge; omega
    have hd : 3 ^ j ∣ r + 1 := by
      rw [heq]
      exact dvd_mul_left _ _
    exact C.led (((pow_dvd_pow 3 h8).trans hd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hrP))
  have hrOdd : r % 2 = 1 := by
    rcases (C.hP r hrP).1.eq_two_or_odd with htwo | hodd
    · exact ((C.hP r hrP).2 htwo).elim
    · exact hodd
  have hi : 1 ≤ i := by
    by_contra hsmall
    have hi0 : i = 0 := by clear * - hsmall; omega
    rw [hi0, pow_zero, one_mul] at heq
    have hd : 2 ∣ r + 1 := by clear * - hrOdd; omega
    rw [heq] at hd
    have hbad : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hd
    norm_num at hbad
  exact SevenSeedBudget.smooth_seed_pow_impossible (C.hP r hrP).1 hmod heq hi hj

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ (opens) X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ (opens) X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ ((opens) X).toFinset, pathWeight (w c)) * threeMass X w3 *
    (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  classical
  have hstate := state
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g weight (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => (weight_bounds (C.hP q (hQP q hq)).1.two_le).1)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, -, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact weight_step hc hc2 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (hg q).1)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ weight q := fun q hq => zero_le_one.trans (weight_one (C.hP q (hRP q hq)).1.two_le)
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, weight q ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact (weight_bounds (C.hP q (hRP q hqR)).1.two_le).2.trans
          (B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1))
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC_base : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    apply SevenMersenneTail.mersenne_tail_bound _ w2 (by clear * - hw2; omega)
    · intro q hq
      have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq)
    · intro q hq
      exact (C.hP q (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1
    · intro q hq he
      apply hstate.2.2.1 3 (by simp)
      simpa only [he] using hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact hpow
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      weight q ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    refine (Finset.prod_le_prod (fun q hq =>
      hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ?_).trans hprodC_base
    intro q hq
    exact (weight_bounds (C.hP q (hRP q
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le).2
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hBP : B ⊆ P := fun q hq =>
    hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ B, q ∉ X := fun q hq =>
    hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hthreeB : ∀ q ∈ B, 3 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
  have hminB : ∀ q ∈ B, w3 ≤ q := by
    intro q hq
    obtain ⟨ha', h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hR, hgq⟩ := Finset.mem_filter.mp ha'
    exact hb q (hRP q hR) (hQX q (hRQ q hR))
      (fun c hc hc2 hdiv => Finset.mem_singleton.mp
        ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3
  have hweightB : ∀ q ∈ B, weight q ≤ threeWeight w3 := by
    intro q hq
    rw [weight_eq_three_of_dvd (hthreeB q hq)]
    exact threeWeight_anti hw3 (hminB q hq)
  have hnonnegB : ∀ q ∈ B, 0 ≤ weight q := fun q hq =>
    zero_le_one.trans (weight_one (C.hP q (hBP hq)).1.two_le)
  have hprodB : ∏ q ∈ B, weight q ≤ threeMass X w3 := by
    cases hs : X.any seedResidues with
    | true =>
      have hpow := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcardB)
      simpa [threeMass, threeCapacity, hs] using hpow
    | false =>
      have hcase := SevenReservedTail.reserved_three_budget C hstate
        (by change X.any SevenHigh.seedResidues = false; exact hs) hBP hBX hthreeB
      have hsmall : B.card + 1 ≤ ledgerLeft X := by
        rcases hcase with hc | ⟨r, hrB, _, hrmod, _, _⟩
        · exact hc
        · exact (seed_not_three_bottom C (hBP hrB) hrmod (by
            intro c hc hc2 hdiv
            have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrB).1).2
            exact Finset.mem_singleton.mp
              ((hg r).2.1 (not_not.mp hg1) c hc hc2 hdiv))).elim
      have hcard : B.card ≤ ledgerLeft X - 1 := by clear * - hsmall; omega
      have hbound := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcard)
      simpa [threeMass, threeCapacity, hs] using hbound
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    weight
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    weight
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ threeMass X w3 := threeMass_nonneg X hw3
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := (possibleRoots) X L V
    let O := (opens) X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * threeMass X w3 *
      (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  dsimp only
  have hps : ∀ p ∈ (possibleRoots) X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f ((possibleRoots) X L V) := fun f => first_ge (hL.trans hV) hps
  apply (root_weight_envelope) C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact (first_bound_of_root) C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply (first_bound_of_root) C state hq hx hsrc
    simp [(closed_filter) C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply (first_bound_of_root) C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [(closed_filter) C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

def classNumerator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) *
    (2 * (threeCut xs O V + 1)) ^ threeCapacity X

def classDenominator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) *
    (2 * threeCut xs O V - 1) ^ threeCapacity X

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (h : (sharpOk) X L V = true) : False := by
  classical
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let W := O.map (anchorCut xs V)
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWden : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hthree : 5 ≤ threeCut xs O V := hcut _
  have hthreeDen : 0 < 2 * threeCut xs O V - 1 := by omega
  have hWD : 0 < D := by
    change 0 < precProd W * (2 * threeCut xs O V - 1) ^ threeCapacity X
    exact Nat.mul_pos hWden (pow_pos hthreeDen _)
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      threeMass X (threeCut xs O V) = (A : ℚ)/(D : ℚ) := by
    have hO : O.Nodup := state.2.1.filter _
    have hanchor : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) =
        (succProd W : ℚ) / (precProd W : ℚ) := by
      rw [← path_product W hW, List.prod_toFinset _ hO]
      simp only [W, List.map_map, Function.comp_def]
    rw [hanchor, threeMass]
    unfold threeWeight
    rw [div_pow, div_mul_div_comm]
    dsimp only [A, D, classNumerator, classDenominator]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one,
      Nat.cast_sub (by clear * - hthree; omega : 1 ≤ 2 * threeCut xs O V),
      Nat.cast_zero, zero_add, W]
  have hmass := (cut_mass) C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * threeMass X (threeCut xs O V) *
    (3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := (balance_q) C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((A : ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < D := by exact_mod_cast hWD
    have hT : (0:ℚ) < 3*(t:ℚ)-5 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by clear * - ht; omega : 5 ≤ 3*t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    nlinarith only [hh]
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : (Ctx) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩

end SevenHighStrong

#print axioms SevenHighStrong.sharpSound
