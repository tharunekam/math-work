import SevenHighStrong
import SevenCandidateWindow
import SevenResidueTableSound

/-!
A parameterized endpoint-weight bound for the high exponent-seven checker.
The partition into anchor, three, and Mersenne roots is the verified
SevenHighStrong proof, adapted from the credited PR #52334 path framework.
This version keeps the valid path weight, the finitely priced endpoint
classes, and the Mersenne product bound explicit. It does not assume that
any concrete certificate is accepted.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenHighStrong

namespace SevenHighEnvelope

theorem root_mass {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N)
    (β W : ℕ → ℚ) (W3 T : ℚ)
    (hbase : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ β q)
    (hedge : ∀ c ∈ P, ∀ p ∈ P, c ≠ 3 → c ∣ p+1 →
      (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hW : ∀ c ∈ opens X, 1 ≤ W c) (hW3 : 1 ≤ W3)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ opens X, c ∣ q+1 → β q ≤ W c)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) →
      3 ∣ q+1 → β q ≤ W3)
    (htail : ∀ Q : Finset ℕ, Q ⊆ P → (∀ q ∈ Q, q ∉ X) →
      (∀ q ∈ Q, ∃ k : ℕ, q+1 = 2^k) → (∏ q ∈ Q, β q) ≤ T) :
    (∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (∏ c ∈ (opens X).toFinset, W c) * W3 ^ threeCapacity X * T := by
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
  have hpath := path_bound g β (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => hbase q (hQP q hq))
    (fun q hq hgq => by
      obtain ⟨_, _, hc3, hcP, _⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact hedge (g q) hcP q (hQP q hq) hc3 (hg q).1)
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
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ β q := fun q hq =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hbase q (hRP q hq))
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
  have hprodA : ∏ q ∈ A, β q ≤ ∏ c ∈ ((opens) X).toFinset, W c := by
    calc
      _ ≤ ∏ q ∈ A, W (g q) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1
      _ = ∏ c ∈ A.image g, W c := (Finset.prod_image (f := fun c => W c) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (hW c (List.mem_toFinset.mp (hsub hc)))))
        (fun c hc _ => hW c (List.mem_toFinset.mp hc))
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
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      β q ≤ T := by
    apply htail _
    · intro q hq
      exact hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · intro q hq
      exact hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    · exact hpow
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hBP : B ⊆ P := fun q hq =>
    hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ B, q ∉ X := fun q hq =>
    hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hthreeB : ∀ q ∈ B, 3 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
  have hweightB : ∀ q ∈ B, β q ≤ W3 := by
    intro q hq
    obtain ⟨ha', h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hR, hgq⟩ := Finset.mem_filter.mp ha'
    exact hb q (hRP q hR) (hQX q (hRQ q hR))
      (fun c hc hc2 hdiv => Finset.mem_singleton.mp
        ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3
  have hnonnegB : ∀ q ∈ B, 0 ≤ β q := fun q hq =>
    hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hprodB : ∏ q ∈ B, β q ≤ W3 ^ threeCapacity X := by
    cases hs : X.any seedResidues with
    | true =>
      have hpow := (SevenReservedTail.prod_le_pow_card B β W3
        hnonnegB hweightB).trans (pow_le_pow_right₀ hW3 hcardB)
      simpa [threeCapacity, hs] using hpow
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
      have hbound := (SevenReservedTail.prod_le_pow_card B β W3
        hnonnegB hweightB).trans (pow_le_pow_right₀ hW3 hcard)
      simpa [threeCapacity, hs] using hbound
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    β
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    β
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens) X).toFinset, W c :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (hW c (List.mem_toFinset.mp hc))
  have hb0 : 0 ≤ W3 ^ threeCapacity X := pow_nonneg (zero_le_one.trans hW3) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

end SevenHighEnvelope

#print axioms SevenHighEnvelope.root_mass
