import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
The abstract forced-forest definitions and forward decoupling proof below
are adapted from Mason Hargrave, *Unitary perfect numbers with nearly
squarefree odd part*, snapshot v6, Zenodo 24734755 (2026). The source is
`lean/Decouple.lean` in DOI 10.5281/zenodo.24734755 and is distributed by
the author under Apache-2.0. Only the dependency closure through `forward`
is included. Changes: use the canonical ancestor import; put declarations
in the local namespace OMA.W35.Forest7321; omit unused material. The
specialization following `forward` is new. No external theorem is assumed.
-/

namespace OMA.W35.Forest7321

/-- `W` is closed for the root `N` with phantom set `Φ`. -/
def ForcedClosed (Φ : Finset ℕ) (N : ℕ) (W : Finset ℕ) : Prop :=
  (∀ p, p.Prime → p ∉ Φ → p ∣ N → p ∈ W) ∧
  (∀ x ∈ W, ∀ p, p.Prime → p ∉ Φ → p ∣ x + 1 → p ∈ W)

/-- The forced forest `F(N)` with phantom set `Φ` (the least `ForcedClosed` set, see `F_closed`,
`F_min`). -/
noncomputable def F (Φ : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun p => ∀ W : Finset ℕ, ForcedClosed Φ N W → p ∈ W)

/-- `N · ∏_{y ∈ F(N)} (y + 1)` -/
noncomputable def Tm (Φ : Finset ℕ) (N : ℕ) : ℕ := N * ∏ y ∈ F Φ N, (y + 1)

/-- identity (T) with phantom exponents `c` -/
def TameWith (Φ : Finset ℕ) (N : ℕ) (c : ℕ → ℕ) : Prop :=
  N * ∏ y ∈ F Φ N, (y + 1) = (∏ q ∈ Φ, q ^ c q) * ∏ y ∈ F Φ N, y


section basic
variable {Φ : Finset ℕ}

theorem odd_of_notin (h2 : 2 ∈ Φ) {x : ℕ} (hx : x.Prime) (hxΦ : x ∉ Φ) : Odd x :=
  hx.eq_two_or_odd'.resolve_left (fun h => hxΦ (h ▸ h2))

/-- a member dividing `y + 1` is smaller than `y` -/
theorem lt_of_dvd_succ (h2 : 2 ∈ Φ) {x y : ℕ} (hx : x.Prime) (hxΦ : x ∉ Φ) (hy : y.Prime)
    (hyΦ : y ∉ Φ) (hd : x ∣ y + 1) : x < y := by
  have hxo := odd_of_notin h2 hx hxΦ
  have hyo := odd_of_notin h2 hy hyΦ
  have h2d : 2 ∣ y + 1 := even_iff_two_dvd.1 hyo.add_one
  have hc : Nat.Coprime 2 x := Nat.coprime_two_left.2 hxo
  have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2d hd
  have := Nat.le_of_dvd (Nat.succ_pos y) h
  have := hx.two_le
  omega

theorem mem_F {N p : ℕ} : p ∈ F Φ N ↔ p < N + 1 ∧ ∀ W, ForcedClosed Φ N W → p ∈ W := by
  classical
  unfold F
  rw [Finset.mem_filter, Finset.mem_range]

theorem F_min {N : ℕ} {W : Finset ℕ} (hW : ForcedClosed Φ N W) : F Φ N ⊆ W :=
  fun _ hp => (mem_F.1 hp).2 W hW

theorem F_sub (h2 : 2 ∈ Φ) {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : p ∈ F Φ N) :
    p.Prime ∧ p ∉ Φ := by
  classical
  have hcl : ForcedClosed Φ N ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p ∉ Φ)) := by
    constructor
    · intro p hp hpΦ hpN
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hpN), hp, hpΦ⟩
    · intro x hx p hp hpΦ hpx
      rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
      have := lt_of_dvd_succ h2 hp hpΦ hx.2.1 hx.2.2 hpx
      exact ⟨by omega, hp, hpΦ⟩
  have := (mem_F.1 hp).2 _ hcl
  rw [Finset.mem_filter] at this
  exact this.2

theorem F_closed (h2 : 2 ∈ Φ) {N : ℕ} (hN : 0 < N) : ForcedClosed Φ N (F Φ N) := by
  constructor
  · intro p hp hpΦ hpN
    rw [mem_F]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hpN), fun W hW => hW.1 p hp hpΦ hpN⟩
  · intro x hx p hp hpΦ hpx
    obtain ⟨hxp, hxΦ⟩ := F_sub h2 hN hx
    have hlt := lt_of_dvd_succ h2 hp hpΦ hxp hxΦ hpx
    have hxN := (mem_F.1 hx).1
    rw [mem_F]
    exact ⟨by omega, fun W hW => hW.2 x ((mem_F.1 hx).2 W hW) p hp hpΦ hpx⟩

/-- every member of the forest has a parent: the root or `y + 1` for a member `y` -/
theorem F_parent (h2 : 2 ∈ Φ) {N : ℕ} (hN : 0 < N) {x : ℕ} (hx : x ∈ F Φ N) :
    x ∣ N ∨ ∃ y ∈ F Φ N, x ∣ y + 1 := by
  classical
  have hW : ForcedClosed Φ N ((F Φ N).filter (fun x => x ∣ N ∨ ∃ y ∈ F Φ N, x ∣ y + 1)) := by
    constructor
    · intro p hp hpΦ hpN
      rw [Finset.mem_filter]
      exact ⟨(F_closed h2 hN).1 p hp hpΦ hpN, Or.inl hpN⟩
    · intro y hy p hp hpΦ hpy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨(F_closed h2 hN).2 y hy.1 p hp hpΦ hpy, Or.inr ⟨y, hy.1, hpy⟩⟩
  have := F_min hW hx
  rw [Finset.mem_filter] at this
  exact this.2

theorem Tm_ne_zero {N : ℕ} (hN : 0 < N) : Tm Φ N ≠ 0 := by
  unfold Tm
  exact mul_ne_zero hN.ne' (Finset.prod_ne_zero_iff.2 (fun y _ => Nat.succ_ne_zero y))

theorem prod_pow_eq {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  unfold Finsupp.prod at h
  rw [Nat.support_factorization] at h
  exact h

/-- the valuations of `(∏_{q∈Φ} q^(c q)) ∏ G` -/
theorem fact_eval {G : Finset ℕ} (hΦ : ∀ q ∈ Φ, q.Prime) (hG : ∀ x ∈ G, x.Prime ∧ x ∉ Φ)
    (c : ℕ → ℕ) (p : ℕ) :
    ((∏ q ∈ Φ, q ^ c q) * ∏ x ∈ G, x).factorization p
      = (if p ∈ Φ then c p else 0) + (if p ∈ G then 1 else 0) := by
  have h1 : ∀ q ∈ Φ, q ^ c q ≠ 0 := fun q hq => pow_ne_zero _ (hΦ q hq).ne_zero
  have h2 : ∀ x ∈ G, x ≠ 0 := fun x hx => (hG x hx).1.ne_zero
  rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.2 h1) (Finset.prod_ne_zero_iff.2 h2),
    Nat.factorization_prod h1, Nat.factorization_prod h2, Finsupp.add_apply,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have e1 : ∀ q ∈ Φ, (q ^ c q).factorization p = if p = q then c p else 0 := by
    intro q hq
    rw [Nat.factorization_pow, (hΦ q hq).factorization, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : q = p
    · subst h; simp
    · simp [h, Ne.symm h]
  have e2 : ∀ x ∈ G, x.factorization p = if p = x then 1 else 0 := by
    intro x hx
    rw [(hG x hx).1.factorization, Finsupp.single_apply]
    by_cases h : x = p
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- tameness from "each member divides `Tm` at most once" -/
theorem tame_of_le_one (_hΦ : ∀ q ∈ Φ, q.Prime) (h2 : 2 ∈ Φ) {N : ℕ} (hN : 0 < N)
    (h : ∀ x ∈ F Φ N, (Tm Φ N).factorization x ≤ 1) :
    TameWith Φ N (Tm Φ N).factorization := by
  have hT0 := Tm_ne_zero (Φ := Φ) hN
  have hdisj : Disjoint Φ (F Φ N) :=
    Finset.disjoint_left.2 (fun q hq hqF => (F_sub h2 hN hqF).2 hq)
  have hdvd : ∀ x ∈ F Φ N, x ∣ Tm Φ N := by
    intro x hx
    unfold Tm
    rcases F_parent h2 hN hx with h1 | ⟨y, hy, h1⟩
    · exact h1.trans (dvd_mul_right _ _)
    · exact (h1.trans (Finset.dvd_prod_of_mem (fun y => y + 1) hy)).trans (dvd_mul_left _ _)
  have hone : ∀ x ∈ F Φ N, (Tm Φ N).factorization x = 1 := by
    intro x hx
    have := (F_sub h2 hN hx).1.factorization_pos_of_dvd hT0 (hdvd x hx)
    have := h x hx
    omega
  have hpf : (Tm Φ N).primeFactors ⊆ Φ ∪ F Φ N := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rw [Finset.mem_union]
    by_cases hpΦ : p ∈ Φ
    · exact Or.inl hpΦ
    · right
      unfold Tm at hpd
      rcases (Nat.Prime.dvd_mul hpp).1 hpd with h1 | h1
      · exact (F_closed h2 hN).1 p hpp hpΦ h1
      · obtain ⟨y, hy, h3⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h1
        exact (F_closed h2 hN).2 y hy p hpp hpΦ h3
  have key : Tm Φ N = ∏ p ∈ Φ ∪ F Φ N, p ^ (Tm Φ N).factorization p := by
    conv_lhs => rw [← prod_pow_eq hT0]
    apply Finset.prod_subset hpf
    intro p _ hp
    have : (Tm Φ N).factorization p = 0 := by
      by_contra hne
      exact hp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne)
    rw [this, pow_zero]
  unfold TameWith
  have e1 : N * ∏ y ∈ F Φ N, (y + 1) = Tm Φ N := rfl
  rw [e1]
  conv_lhs => rw [key]
  rw [Finset.prod_union hdisj]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [hone x hx, pow_one]

theorem pair_dvd {s : Finset ℕ} (f : ℕ → ℕ) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    f a * f b ∣ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha,
    ← Finset.mul_prod_erase (s.erase a) f (Finset.mem_erase.2 ⟨hab.symm, hb⟩), ← mul_assoc]
  exact dvd_mul_right _ _

end basic

/-- Decoupling, "only if" direction, for an abstract identity
`(∏_{r∈I} N r) ∏_{x∈S}(x+1) = (∏_{q∈Φ} q^(E q)) ∏S`. -/
theorem forward {Φ I S : Finset ℕ} {N E : ℕ → ℕ} (hΦ : ∀ q ∈ Φ, q.Prime) (h2 : 2 ∈ Φ)
    (hN : ∀ r ∈ I, 0 < N r) (hS : ∀ x ∈ S, x.Prime ∧ x ∉ Φ)
    (hE : (∏ r ∈ I, N r) * ∏ x ∈ S, (x + 1) = (∏ q ∈ Φ, q ^ E q) * ∏ x ∈ S, x) :
    (∀ r ∈ I, TameWith Φ (N r) (Tm Φ (N r)).factorization) ∧
    (∀ r ∈ I, ∀ s ∈ I, r ≠ s → Disjoint (F Φ (N r)) (F Φ (N s))) ∧
    S = I.biUnion (fun r => F Φ (N r)) ∧
    (∀ q ∈ Φ, ∑ r ∈ I, (Tm Φ (N r)).factorization q = E q) := by
  have hR0 : (∏ q ∈ Φ, q ^ E q) * ∏ x ∈ S, x ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun q hq => pow_ne_zero _ (hΦ q hq).ne_zero))
      (Finset.prod_ne_zero_iff.2 (fun x hx => (hS x hx).1.ne_zero))
  have hRf := fact_eval hΦ hS E
  -- no member of `S` divides the left side twice
  have hsq : ∀ x ∈ S, ¬ x * x ∣ (∏ r ∈ I, N r) * ∏ x ∈ S, (x + 1) := by
    intro x hx hxx
    rw [hE] at hxx
    have := ((hS x hx).1.pow_dvd_iff_le_factorization hR0).1 (by rw [pow_two]; exact hxx)
    rw [hRf] at this
    simp [hx, (hS x hx).2] at this
  -- a prime outside `Φ` dividing the left side lies in `S`
  have hmemS : ∀ p, p.Prime → p ∉ Φ → p ∣ (∏ r ∈ I, N r) * ∏ x ∈ S, (x + 1) → p ∈ S := by
    intro p hp hpΦ hpL
    rw [hE] at hpL
    rcases (Nat.Prime.dvd_mul hp).1 hpL with h1 | h1
    · obtain ⟨q, hq, h3⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h1
      have := (Nat.prime_dvd_prime_iff_eq hp (hΦ q hq)).1 (hp.dvd_of_dvd_pow h3)
      exact absurd (this ▸ hq) hpΦ
    · obtain ⟨x, hx, h3⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h1
      rw [(Nat.prime_dvd_prime_iff_eq hp (hS x hx).1).1 h3]
      exact hx
  have hNL : ∀ r ∈ I, N r ∣ (∏ r ∈ I, N r) * ∏ x ∈ S, (x + 1) :=
    fun r hr => (Finset.dvd_prod_of_mem N hr).trans (dvd_mul_right _ _)
  have hyL : ∀ y ∈ S, y + 1 ∣ (∏ r ∈ I, N r) * ∏ x ∈ S, (x + 1) :=
    fun y hy => (Finset.dvd_prod_of_mem (fun x => x + 1) hy).trans (dvd_mul_left _ _)
  have hFS : ∀ r ∈ I, F Φ (N r) ⊆ S := by
    intro r hr
    apply F_min
    exact ⟨fun p hp hpΦ hpN => hmemS p hp hpΦ (hpN.trans (hNL r hr)),
      fun x hx p hp hpΦ hpx => hmemS p hp hpΦ (hpx.trans (hyL x hx))⟩
  have hB : ∀ x ∈ S, x ≤ S.sup id := fun x hx => Finset.le_sup (f := id) hx
  -- the forests are pairwise disjoint (downward induction from the top)
  have hdisj : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → Disjoint (F Φ (N r)) (F Φ (N s)) := by
    intro r hr s hs hrs
    rw [Finset.disjoint_left]
    have main : ∀ k, ∀ x, S.sup id - x = k → x ∈ F Φ (N r) → x ∈ F Φ (N s) → False := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hk hxr hxs
        have hxS := hFS r hr hxr
        rcases F_parent h2 (hN r hr) hxr with h1 | ⟨y, hy, h1⟩ <;>
          rcases F_parent h2 (hN s hs) hxs with h3 | ⟨y', hy', h3⟩
        · exact hsq x hxS ((mul_dvd_mul h1 h3).trans ((pair_dvd N hr hs hrs).trans
            (dvd_mul_right _ _)))
        · exact hsq x hxS ((mul_dvd_mul h1 h3).trans (mul_dvd_mul (Finset.dvd_prod_of_mem N hr)
            (Finset.dvd_prod_of_mem (fun x => x + 1) (hFS s hs hy'))))
        · exact hsq x hxS ((mul_dvd_mul h3 h1).trans (mul_dvd_mul (Finset.dvd_prod_of_mem N hs)
            (Finset.dvd_prod_of_mem (fun x => x + 1) (hFS r hr hy))))
        · by_cases hyy : y = y'
          · subst hyy
            have hyS := hFS r hr hy
            have hlt := lt_of_dvd_succ h2 (hS x hxS).1 (hS x hxS).2 (hS y hyS).1 (hS y hyS).2 h1
            have := hB y hyS
            exact ih (S.sup id - y) (by omega) y rfl hy hy'
          · exact hsq x hxS ((mul_dvd_mul h1 h3).trans ((pair_dvd (fun x => x + 1) (hFS r hr hy)
              (hFS s hs hy') hyy).trans (dvd_mul_left _ _)))
    exact fun x hxr hxs => main _ x rfl hxr hxs
  -- every member of `S` lies in some forest (downward induction from the top)
  have hcov : ∀ x ∈ S, ∃ r ∈ I, x ∈ F Φ (N r) := by
    have main : ∀ k, ∀ x ∈ S, S.sup id - x = k → ∃ r ∈ I, x ∈ F Φ (N r) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hxS hk
        obtain ⟨hxp, hxΦ⟩ := hS x hxS
        have hxL : x ∣ (∏ r ∈ I, N r) * ∏ x ∈ S, (x + 1) := by
          rw [hE]
          exact (Finset.dvd_prod_of_mem (fun x => x) hxS).trans (dvd_mul_left _ _)
        rcases (Nat.Prime.dvd_mul hxp).1 hxL with h1 | h1
        · obtain ⟨r, hr, h3⟩ := (Prime.dvd_finsetProd_iff hxp.prime _).1 h1
          exact ⟨r, hr, (F_closed h2 (hN r hr)).1 x hxp hxΦ h3⟩
        · obtain ⟨y, hy, h3⟩ := (Prime.dvd_finsetProd_iff hxp.prime _).1 h1
          have hlt := lt_of_dvd_succ h2 hxp hxΦ (hS y hy).1 (hS y hy).2 h3
          have := hB y hy
          obtain ⟨r, hr, hyr⟩ := ih (S.sup id - y) (by omega) y hy rfl
          exact ⟨r, hr, (F_closed h2 (hN r hr)).2 y hyr x hxp hxΦ h3⟩
    exact fun x hx => main _ x hx rfl
  have hcovEq : S = I.biUnion (fun r => F Φ (N r)) := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, h⟩ := hcov x hx
      exact Finset.mem_biUnion.2 ⟨r, hr, h⟩
    · intro x hx
      obtain ⟨r, hr, h⟩ := Finset.mem_biUnion.1 hx
      exact hFS r hr h
  have hPD : (I : Set ℕ).PairwiseDisjoint (fun r => F Φ (N r)) :=
    fun r hr s hs hrs => hdisj r hr s hs hrs
  have hLprod : (∏ r ∈ I, N r) * ∏ x ∈ S, (x + 1) = ∏ r ∈ I, Tm Φ (N r) := by
    unfold Tm
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [hcovEq, Finset.prod_biUnion hPD]
  have hT0 : ∀ r ∈ I, Tm Φ (N r) ≠ 0 := fun r hr => Tm_ne_zero (hN r hr)
  refine ⟨?_, hdisj, hcovEq, ?_⟩
  · intro r hr
    apply tame_of_le_one hΦ h2 (hN r hr)
    intro x hx
    have hxS := hFS r hr hx
    have hle := (Nat.factorization_le_iff_dvd (hT0 r hr) hR0).2
      (by rw [← hE, hLprod]; exact Finset.dvd_prod_of_mem _ hr)
    have h := hle x
    rw [hRf] at h
    simpa [hxS, (hS x hxS).2] using h
  · intro q hq
    have hqS : q ∉ S := fun h => (hS q h).2 hq
    have h1 : (∏ r ∈ I, Tm Φ (N r)).factorization q = E q := by
      rw [← hLprod, hE, hRf]
      simp [hq, hqS]
    rw [Nat.factorization_prod hT0, Finsupp.finsetSum_apply] at h1
    exact h1

/-! New specialization of the abstract identity to the three sources. -/

theorem coefficient_closed :
    ForcedClosed ({2, 5} : Finset ℕ) 626 ({313, 157, 79} : Finset ℕ) := by
  constructor
  · intro p hp hΦ hd
    have hd' : p ∣ 2 * 313 := by simpa using hd
    rcases hp.dvd_mul.mp hd' with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      exact False.elim (hΦ (by simp [he]))
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 313)).mp h
      simp [he]
  · intro x hx p hp hΦ hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · have hd' : p ∣ 2 * 157 := by simpa using hd
      rcases hp.dvd_mul.mp hd' with h | h
      · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        exact False.elim (hΦ (by simp [he]))
      · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 157)).mp h
        simp [he]
    · have hd' : p ∣ 2 * 79 := by simpa using hd
      rcases hp.dvd_mul.mp hd' with h | h
      · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        exact False.elim (hΦ (by simp [he]))
      · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 79)).mp h
        simp [he]
    · have hd' : p ∣ 2 ^ 4 * 5 := by simpa using hd
      rcases hp.dvd_mul.mp hd' with h | h
      · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
        exact False.elim (hΦ (by simp [he]))
      · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h
        exact False.elim (hΦ (by simp [he]))

theorem coefficient_forest :
    F ({2, 5} : Finset ℕ) 626 = ({313, 157, 79} : Finset ℕ) := by
  apply Finset.Subset.antisymm (F_min coefficient_closed)
  have hcl := F_closed (Φ := ({2, 5} : Finset ℕ)) (N := 626) (by simp) (by norm_num)
  have h313 := hcl.1 313 (by norm_num) (by norm_num) (by norm_num)
  have h157 := hcl.2 313 h313 157 (by norm_num) (by norm_num) (by norm_num)
  have h79 := hcl.2 157 h157 79 (by norm_num) (by norm_num) (by norm_num)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact h313
  · exact h157
  · exact h79

theorem coefficient_valuations :
    (Tm ({2, 5} : Finset ℕ) 626).factorization 2 = 7 ∧
    (Tm ({2, 5} : Finset ℕ) 626).factorization 5 = 1 := by
  let c : ℕ → ℕ := fun q => if q = 2 then 7 else 1
  have hpΦ : ∀ q ∈ ({2, 5} : Finset ℕ), q.Prime := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  have hpZ : ∀ x ∈ ({313, 157, 79} : Finset ℕ), x.Prime ∧ x ∉ ({2, 5} : Finset ℕ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have hTm : Tm ({2, 5} : Finset ℕ) 626 =
      (∏ q ∈ ({2, 5} : Finset ℕ), q ^ c q) * ∏ x ∈ ({313, 157, 79} : Finset ℕ), x := by
    rw [Tm, coefficient_forest]
    norm_num [c, Finset.prod_insert, Finset.prod_singleton]
  rw [hTm, fact_eval hpΦ hpZ c 2, fact_eval hpΦ hpZ c 5]
  norm_num [c]

theorem tame_pair_eq {V : ℕ} {c : ℕ → ℕ} (h : TameWith ({2, 5} : Finset ℕ) V c) :
    V * ∏ p ∈ F ({2, 5} : Finset ℕ) V, (p + 1) =
      2 ^ c 2 * 5 ^ c 5 * ∏ p ∈ F ({2, 5} : Finset ℕ) V, p := by
  unfold TameWith at h
  rwa [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 5)] at h

/-- Forest balance, disjointness and closure, specialized to the natural-number
balance but with abstract positive factors `U` and `V` of the initial seed.
The exponent pair from the 626 component is (7,1), counting its root as well. -/
theorem three_seed_partition {m U V : ℕ} {P : Finset ℕ}
    (hU : 0 < U) (hV : 0 < V) (hUV : U * V = 2 ^ m + 1) (h5U : 5 ∣ U)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    ∃ A R : Finset ℕ, ∃ B C g h : ℕ,
      A = F ({2, 5} : Finset ℕ) U ∧ R = F ({2, 5} : Finset ℕ) V ∧
      P = A ∪ (R ∪ ({313, 157, 79} : Finset ℕ)) ∧
      Disjoint A R ∧ Disjoint A ({313, 157, 79} : Finset ℕ) ∧
      Disjoint R ({313, 157, 79} : Finset ℕ) ∧
      A ⊆ P ∧ R ⊆ P ∧
      ForcedClosed ({2, 5} : Finset ℕ) U A ∧ ForcedClosed ({2, 5} : Finset ℕ) V R ∧
      B + C + 6 = m ∧ g + h = 3 ∧ 1 ≤ g ∧ g ≤ 3 ∧
      U * ∏ p ∈ A, (p + 1) = 2 ^ B * 5 ^ g * ∏ p ∈ A, p ∧
      V * ∏ p ∈ R, (p + 1) = 2 ^ C * 5 ^ h * ∏ p ∈ R, p ∧
      (∏ p ∈ A, (p + 1)) ∣ 2 ^ B * 5 ^ g * ∏ p ∈ A, p ∧
      (∏ p ∈ R, (p + 1)) ∣ 2 ^ C * 5 ^ h * ∏ p ∈ R, p := by
  classical
  let Φ : Finset ℕ := {2, 5}
  let I : Finset ℕ := {0, 1, 2}
  let N : ℕ → ℕ := fun i => if i = 0 then U else if i = 1 then V else 626
  let e : ℕ → ℕ := fun p => if p = 2 then m + 1 else 4
  have hΦ : ∀ q ∈ Φ, q.Prime := by
    intro q hq
    simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  have h2 : 2 ∈ Φ := by simp [Φ]
  have h5 : 5 ∈ Φ := by simp [Φ]
  have hN : ∀ i ∈ I, 0 < N i := by
    intro i _
    simp only [N]
    split
    · exact hU
    · split
      · exact hV
      · norm_num
  have hP' : ∀ p ∈ P, p.Prime ∧ p ∉ Φ := by
    intro p hp
    refine ⟨(hP p hp).1, ?_⟩
    intro hq
    simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq
    · exact (hP p hp).2 hq
    · exact hP5 (hq ▸ hp)
  have hE : (∏ i ∈ I, N i) * ∏ p ∈ P, (p + 1) =
      (∏ q ∈ Φ, q ^ e q) * ∏ p ∈ P, p := by
    have hNI : ∏ i ∈ I, N i = U * (V * 626) := by
      norm_num [I, N, Finset.prod_insert, Finset.prod_singleton]
    have hΦe : ∏ q ∈ Φ, q ^ e q = 2 ^ (m + 1) * 5 ^ 4 := by
      norm_num [Φ, e, Finset.prod_insert, Finset.prod_singleton]
    rw [hNI, hΦe, ← mul_assoc, hUV]
    exact E
  obtain ⟨ht, hdisj, hcov, hsums⟩ := forward hΦ h2 hN hP' hE
  have i0 : 0 ∈ I := by simp [I]
  have i1 : 1 ∈ I := by simp [I]
  have i2 : 2 ∈ I := by simp [I]
  let A := F Φ U
  let R := F Φ V
  let B := (Tm Φ U).factorization 2
  let C := (Tm Φ V).factorization 2
  let g := (Tm Φ U).factorization 5
  let h := (Tm Φ V).factorization 5
  have hA := tame_pair_eq (ht 0 i0)
  have hR := tame_pair_eq (ht 1 i1)
  change U * ∏ p ∈ A, (p + 1) = 2 ^ B * 5 ^ g * ∏ p ∈ A, p at hA
  change V * ∏ p ∈ R, (p + 1) = 2 ^ C * 5 ^ h * ∏ p ∈ R, p at hR
  have hz : F Φ 626 = ({313, 157, 79} : Finset ℕ) := coefficient_forest
  have hpart : P = A ∪ (R ∪ ({313, 157, 79} : Finset ℕ)) := by
    simpa [I, N, A, R, Finset.biUnion_insert, Finset.singleton_biUnion, hz] using hcov
  have hAR : Disjoint A R := hdisj 0 i0 1 i1 (by decide)
  have hAZ : Disjoint A ({313, 157, 79} : Finset ℕ) := by
    rw [← hz]
    exact hdisj 0 i0 2 i2 (by decide)
  have hRZ : Disjoint R ({313, 157, 79} : Finset ℕ) := by
    rw [← hz]
    exact hdisj 1 i1 2 i2 (by decide)
  have hB : B + C + 6 = m := by
    have t := hsums 2 h2
    have hz2 : (Tm Φ 626).factorization 2 = 7 := coefficient_valuations.1
    simp [I, N, e, hz2, Finset.sum_insert, Finset.sum_singleton] at t
    dsimp [B, C]
    omega
  have hg : g + h = 3 := by
    have t := hsums 5 h5
    have hz5 : (Tm Φ 626).factorization 5 = 1 := coefficient_valuations.2
    simp [I, N, e, hz5, Finset.sum_insert, Finset.sum_singleton] at t
    dsimp [g, h]
    omega
  have hgpos : 1 ≤ g := by
    exact (show Nat.Prime 5 by norm_num).factorization_pos_of_dvd (Tm_ne_zero hU)
      (h5U.trans (dvd_mul_right U _))
  have hAP : A ⊆ P := by rw [hpart]; exact Finset.subset_union_left
  have hRP : R ⊆ P := by
    rw [hpart]
    intro p hp
    exact Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  refine ⟨A, R, B, C, g, h, rfl, rfl, hpart, hAR, hAZ, hRZ, hAP, hRP,
    F_closed h2 hU, F_closed h2 hV, hB, hg, hgpos, by omega, hA, hR, ?_, ?_⟩
  · rw [← hA]
    exact dvd_mul_left _ _
  · rw [← hR]
    exact dvd_mul_left _ _

/-- An odd initial seed above 125 cannot have an empty forest when its
phantom-five demand is at most three. This supplies the strict lower
abundance bound without identifying any large prime divisor. -/
theorem nonempty_of_large_odd_seed {U B g : ℕ} {A : Finset ℕ}
    (hodd : ¬ 2 ∣ U) (hlarge : 125 < U) (hg : g ≤ 3)
    (hA : U * ∏ p ∈ A, (p + 1) = 2 ^ B * 5 ^ g * ∏ p ∈ A, p) : A.Nonempty := by
  classical
  by_contra hempty
  have ha : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  have eqn : U = 2 ^ B * 5 ^ g := by simpa [ha] using hA
  have hb : B = 0 := by
    cases B with
    | zero => rfl
    | succ b =>
      exfalso
      apply hodd
      rw [eqn, pow_succ]
      exact (dvd_mul_left 2 _).trans (dvd_mul_right _ _)
  have heq : U = 5 ^ g := by simpa [hb] using eqn
  have hle : 5 ^ g ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) hg
  omega

end OMA.W35.Forest7321
