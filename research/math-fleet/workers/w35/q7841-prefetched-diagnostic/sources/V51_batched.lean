import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Exact finite successor and abundance certificate for q=7841.

Generated from tree-budget-k256.json and finite-certificates.json.
The generator is untrusted: all arithmetic assertions below are checked
by the Lean kernel, and all inequalities use the exact balance equation.
-/

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem w35_weighted_abund {m K K' : ℕ} {P A : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK' : 0 < K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p) (hA : A ⊆ P) :
    K' * ∏ p ∈ A, (p + 1) < 2 * K * ∏ p ∈ A, p := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  rw [← Finset.prod_sdiff hA, ← Finset.prod_sdiff hA (f := fun p => p)] at E
  have hle : ∏ p ∈ P \ A, p ≤ ∏ p ∈ P \ A, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYD : 0 < ∏ p ∈ P \ A, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  by_contra hcon
  rw [not_lt] at hcon
  have hXA : 0 < ∏ p ∈ A, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have h1 : 2 ^ (m + 1) * K * ((∏ p ∈ P \ A, p) * ∏ p ∈ A, p) ≤
      2 ^ m * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by
    rw [pow_succ]
    calc
      2 ^ m * 2 * K * ((∏ p ∈ P \ A, p) * ∏ p ∈ A, p) =
          2 ^ m * (∏ p ∈ P \ A, p) * (2 * K * ∏ p ∈ A, p) := by ring
      _ ≤ 2 ^ m * (∏ p ∈ P \ A, p) * (K' * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_left _ hcon
      _ ≤ 2 ^ m * (∏ p ∈ P \ A, (p + 1)) * (K' * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = 2 ^ m * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by ring
  have h2 : 2 ^ m * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hK')
      (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

set_option maxHeartbeats 4000000 in
theorem w35_master5_even {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (thr : ℕ) (I IL Ms : Finset ℕ) (hIP : I ⊆ P) (hI : ∀ p ∈ P, p < thr → p ∈ I)
    (hIL : ∀ q ∈ I, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) → q ∈ IL) (hILI : IL ⊆ I)
    (hMs : ∀ q ∈ ({3, 7, 31, 127} : Finset ℕ), thr ≤ q → q ∉ I → q ∈ Ms)
    (hMs2 : ∀ q ∈ Ms, 2 ≤ q)
    (c5 : ℕ) (hc5 : 5 ^ c5 ∣ ∏ p ∈ I, (p + 1))
    (zm : ℕ) (hzm2 : 2 ≤ zm)
    (hzm : ∀ q : ℕ, q.Prime → thr ≤ q → q ∉ I →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) → 5 ∣ q + 1 → zm ≤ q) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ((∏ q ∈ IL, β q) *
      (∏ q ∈ Ms, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (2048 / 2047) *
      (((zm : ℚ) + 1) / ((zm : ℚ) - 1)) ^ (3 - c5)) := by
  classical
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK54 (by norm_num) E β hB h4
  have hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hβ1 : ∀ p ∈ P, 1 ≤ β p := fun p hp => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hB1 : ∀ q : ℕ, 2 ≤ q → (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hβ0 : ∀ q ∈ L, 0 ≤ β q := fun q hq => le_trans zero_le_one (hβ1 q (hLP hq))
  have hBq : ∀ q ∈ L, β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => (hB q (hLP hq)).2
  have p1 : ∏ q ∈ L.filter (fun q => q ∈ I), β q ≤ ∏ q ∈ IL, β q := by
    refine Finset.prod_le_prod_of_subset_of_one_le (f := β) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqL, hqI⟩ := Finset.mem_filter.mp hq
      exact hIL q hqI (hleaf q hqL)
    · intro q hq
      exact hβ0 q (Finset.mem_filter.mp hq).1
    · intro q hq _
      exact hβ1 q (hIP (hILI hq))
  have hge : ∀ q ∈ L.filter (fun q => q ∉ I), thr ≤ q := fun q hq => by
    obtain ⟨hqL, hqI⟩ := Finset.mem_filter.mp hq
    by_contra h
    exact hqI (hI q (hLP hqL) (by omega))
  have hZsub : (L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1) ⊆ P := fun q hq =>
    hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hZcard : c5 + ((L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1)).card ≤ 3 := by
    by_contra hcon
    apply budget_kernel5 hP hP5 E (Finset.union_subset hIP hZsub)
    have hdisj : Disjoint I ((L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1)) :=
      Finset.disjoint_left.mpr (fun q hqI hqZ =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hqZ).1).2 hqI)
    rw [Finset.prod_union hdisj]
    have hZd : 5 ^ ((L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1)).card ∣
        ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => (Finset.mem_filter.mp hq).2)
    have h55 : 5 ≤ 1 + (c5 + ((L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1)).card) := by omega
    apply (Nat.pow_dvd_pow 5 h55).trans
    rw [pow_add, pow_one, pow_add]
    exact mul_dvd_mul hN5 (mul_dvd_mul hc5 hZd)
  have pZ : ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1), β q ≤
      (((zm : ℚ) + 1) / ((zm : ℚ) - 1)) ^ (3 - c5) := by
    have h1 : ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1), β q ≤
        ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1),
          (((zm : ℚ) + 1) / ((zm : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp
        (Finset.mem_filter.mp hq).1).1) (fun q hq => ?_)
      obtain ⟨hq1, h5⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hqI⟩ := Finset.mem_filter.mp hq1
      exact (hBq q hqL).trans (B_anti hzm2
        (hzm q (hP q (hLP hqL)).1 (hge q hq1) hqI (hleaf q hqL) h5))
    rw [Finset.prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ (hB1 zm hzm2) (by omega))
  have hM2pow : ∀ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => ¬ 5 ∣ q + 1),
      ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, h5⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, -⟩ := Finset.mem_filter.mp hq1
    exact two_pow_of_no_odd_prime (fun c hc h2 hd => h5 (hleaf q hqL c hc h2 hd ▸ hd))
  have pM : ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => ¬ 5 ∣ q + 1), β q ≤
      (∏ q ∈ Ms, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (2048 / 2047) := by
    set M2 := (L.filter (fun q => q ∉ I)).filter (fun q => ¬ 5 ∣ q + 1) with hM2
    have hM2L : ∀ q ∈ M2, q ∈ L := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hsplit := Finset.prod_filter_mul_prod_filter_not M2 (fun q => q < 8191) β
    have hsmall : ∏ q ∈ M2.filter (fun q => q < 8191), β q ≤
        ∏ q ∈ Ms, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      calc ∏ q ∈ M2.filter (fun q => q < 8191), β q
          ≤ ∏ q ∈ M2.filter (fun q => q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
            Finset.prod_le_prod (fun q hq => hβ0 q (hM2L q (Finset.mem_filter.mp hq).1))
              (fun q hq => hBq q (hM2L q (Finset.mem_filter.mp hq).1))
        _ ≤ ∏ q ∈ Ms, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
            refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_ ?_
            · intro q hq
              obtain ⟨hqM, hlt⟩ := Finset.mem_filter.mp hq
              obtain ⟨hq1, -⟩ := Finset.mem_filter.mp hqM
              obtain ⟨k, hk⟩ := hM2pow q hqM
              have hm := mersenne_small (hP q (hLP (hM2L q hqM))).1 hk hlt
              refine hMs q ?_ (hge q hq1) (Finset.mem_filter.mp hq1).2
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact hm
            · intro q hq
              exact le_trans zero_le_one (hB1 q (hP q (hLP (hM2L q
                (Finset.mem_filter.mp hq).1))).1.two_le)
            · intro q hq _
              exact hB1 q (hMs2 q hq)
    have htail : ∏ q ∈ M2.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
      have hmemT : ∀ q ∈ M2.filter (fun q => ¬ q < 8191), q ∈ M2 ∧ 8191 ≤ q := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
        exact ⟨h1, by omega⟩
      have hle : ∏ q ∈ M2.filter (fun q => ¬ q < 8191), β q ≤
          ∏ q ∈ M2.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod (fun q hq => hβ0 q (hM2L q (hmemT q hq).1))
          (fun q hq => hBq q (hM2L q (hmemT q hq).1))
      have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
        (fun q hq q' hq' hlt => by
          obtain ⟨k, hk⟩ := hM2pow q (hmemT q hq).1
          obtain ⟨k', hk'⟩ := hM2pow q' (hmemT q' hq').1
          have hkk : k < k' := by
            by_contra hcon
            have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ] at this
          omega)
      refine hle.trans (htb.trans ?_)
      norm_num
    rw [← hsplit]
    refine mul_le_mul hsmall htail ?_ ?_
    · exact Finset.prod_nonneg fun q hq => hβ0 q (hM2L q (Finset.mem_filter.mp hq).1)
    · exact Finset.prod_nonneg fun q hq => le_trans zero_le_one (hB1 q (hMs2 q hq))
  have hL : ∏ q ∈ L, β q ≤ (∏ q ∈ IL, β q) * (∏ q ∈ Ms, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      (2048 / 2047) * (((zm : ℚ) + 1) / ((zm : ℚ) - 1)) ^ (3 - c5) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ I),
      ← Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => q ∉ I)) (fun q => 5 ∣ q + 1)]
    have n1 : 0 ≤ ∏ q ∈ L.filter (fun q => q ∈ I), β q :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1
    have n2 : 0 ≤ ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1), β q :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have n3 : 0 ≤ ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => ¬ 5 ∣ q + 1), β q :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have n4 : 0 ≤ ∏ q ∈ IL, β q := Finset.prod_nonneg fun q hq => le_trans zero_le_one (hβ1 q (hIP (hILI hq)))
    have n5 : 0 ≤ (∏ q ∈ Ms, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (2048 / 2047) :=
      mul_nonneg (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hB1 q (hMs2 q hq))) (by norm_num)
    calc (∏ q ∈ L.filter (fun q => q ∈ I), β q) *
          ((∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1), β q) *
            ∏ q ∈ (L.filter (fun q => q ∉ I)).filter (fun q => ¬ 5 ∣ q + 1), β q)
        ≤ (∏ q ∈ IL, β q) * ((((zm : ℚ) + 1) / ((zm : ℚ) - 1)) ^ (3 - c5) *
            ((∏ q ∈ Ms, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (2048 / 2047))) :=
          mul_le_mul p1 (mul_le_mul pZ pM n3 (pow_nonneg (le_trans zero_le_one (hB1 zm hzm2)) _))
            (mul_nonneg n2 n3) n4
      _ = _ := by ring
  have e : (((1 + 5 ^ 4 : ℕ) : ℚ) / ((5 ^ 4 : ℕ) : ℚ)) = 626 / 625 := by norm_num
  rw [e] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_left hL (by positivity))

theorem w35_fin32 {m : ℕ} (hm : 32 ≤ m) {X : ℚ} (h : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * X)
    (hlt : (1 + 1 / 4294967296) * (626 / 625) * X < 2) : False := by
  have h2 : (2 : ℚ) ^ 32 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hpos : (0 : ℚ) < 2 ^ m := by positivity
  have h3 : 1 / (2 : ℚ) ^ m ≤ 1 / 4294967296 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    norm_num at h2 ⊢
    linarith
  have hX : 0 ≤ X := by
    by_contra hneg
    push_neg at hneg
    have : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * X < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * X ≤ (1 + 1 / 4294967296) * (626 / 625) * X := by
    apply mul_le_mul_of_nonneg_right _ hX
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    linarith
  linarith

theorem w35_q7841_five_and_lower {m : ℕ}
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1) :
    5 ∣ 2 ^ m + 1 ∧ 32 ≤ m := by
  constructor
  · exact (show 5 ∣ 2 ^ (2 * 7841) + 1 from by decide +kernel).trans hd
  · have hdle : 2 ^ (2 * 7841) + 1 ≤ 2 ^ m + 1 :=
      Nat.le_of_dvd (by positivity) hd
    have hlarge : 2 ^ 32 ≤ 2 ^ (2 * 7841) :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    by_contra hlt
    have hsmall : 2 ^ m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 32 ≤ (2 : ℕ) ^ 31 := le_trans hlarge (le_trans (by omega) hsmall)
    norm_num at this

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (budget_kernel5)

theorem w35_extra_five_forbidden {m : ℕ} {P I : Finset ℕ} {c5 p : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ q ∈ P, q)
    (hN5 : 5 ∣ 2 ^ m + 1) (hIP : I ⊆ P)
    (hc5 : 5 ^ c5 ∣ ∏ q ∈ I, (q + 1)) (hc5le : c5 ≤ 3)
    (hp : p ∈ P) (hpI : p ∉ I) : ¬ 5 ^ (4 - c5) ∣ p + 1 := by
  classical
  intro hd
  apply budget_kernel5 hP hP5 E (Finset.insert_subset hp hIP)
  rw [Finset.prod_insert hpI]
  have hexp : 1 + (4 - c5) + c5 = 5 := by omega
  have hprod : 5 ^ (1 + (4 - c5) + c5) ∣
      (2 ^ m + 1) * ((p + 1) * ∏ q ∈ I, (q + 1)) := by
    simpa only [pow_add, pow_one, mul_assoc] using
      (mul_dvd_mul (mul_dvd_mul hN5 hd) hc5)
  simpa only [hexp] using hprod

set_option maxHeartbeats 1000000 in
theorem w35_finite_conditions {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (hs : 470461 ∣ 2 ^ m + 1)
    (I C : Finset ℕ) (D : Finset (ℕ × ℕ)) (thr c5 : ℕ)
    (hIP : I ⊆ P) (hI : ∀ p ∈ P, p < thr → p ∈ I)
    (hc5 : 5 ^ c5 ∣ ∏ p ∈ I, (p + 1)) (hc5le : c5 ≤ 3)
    (hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5)
    (hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1) :
    (∀ p ∈ P, ∀ c ∈ C, c ∣ p + 1 → c ∈ P) ∧
      ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ (p < thr → p ∈ I) ∧
        (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
        (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
        (p ∉ I → ¬ 5 ^ (4 - c5) ∣ p + 1) ∧
        ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1 := by
  classical
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  refine ⟨?_, ?_⟩
  · intro p hp c hc hd
    exact S1 c (hC c hc).1 (hC c hc).2.1 (hnz (hC c hc).2.2) p hp hd
  · intro p hp
    refine ⟨(hP p hp).1, (hP p hp).2, ?_, hI p hp, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      exact hP5 (he ▸ hp)
    · intro c hc
      exact S6 c (hC c hc).1 (hC c hc).2.1 (hnz (hC c hc).2.2) p hp
    · intro z hz hd
      obtain ⟨hzprime, hz2, hz5, hzI, hzd⟩ := hD z hz
      exact S3 z.1 hzprime hz2 (hnz hz5) p hp z.2 (hIP hzI) hd hzd
    · intro hpI
      exact w35_extra_five_forbidden hP hP5 E hN5 hIP hc5 hc5le hp hpI
    · exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num))
        (by norm_num) p hp
    · exact S4 470461 (by norm_num) (by norm_num) (hnz (by norm_num)) hs p hp

theorem w35_lift_finite_conditions {P C : Finset ℕ} {G0 G : ℕ → Prop}
    (hNext : ∀ p ∈ P, ∀ c ∈ C, c ∣ p + 1 → c ∈ P)
    (hG0 : ∀ p ∈ P, G0 p) (hG : ∀ p ∈ P, G p) :
    ∀ p ∈ P, G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G c := by
  intro p hp
  exact ⟨hG0 p hp, fun c hc hd => hG c (hNext p hp c hc hd)⟩

theorem w35_prime_bounded_bool_iff {p B : ℕ} (hpB : p < B * B) :
    p.Prime ↔
      (decide (2 ≤ p) && Nat.allLTTR (min B p)
        (fun d _ => decide (2 ≤ d → ¬ d ∣ p))) = true := by
  constructor
  · intro hp
    apply Bool.and_eq_true.mpr
    refine ⟨decide_eq_true hp.two_le, ?_⟩
    apply Nat.allLTTR_eq_true.mpr
    intro d hd
    apply decide_eq_true
    intro hd2
    exact (Nat.prime_def_lt'.mp hp).2 d hd2
      (lt_of_lt_of_le hd (Nat.min_le_right B p))
  · intro htest
    obtain ⟨h2, hall⟩ := Bool.and_eq_true.mp htest
    have hp2 : 2 ≤ p := of_decide_eq_true h2
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hp2, ?_⟩
    intro d hd2 hdsqrt
    have hsqrt : Nat.sqrt p < B := Nat.sqrt_lt.mpr hpB
    have hdp : d < p := lt_of_le_of_lt hdsqrt (Nat.sqrt_lt_self hp2)
    have hdB : d < B := lt_of_le_of_lt hdsqrt hsqrt
    have hdmin : d < min B p := lt_min hdB hdp
    exact (of_decide_eq_true ((Nat.allLTTR_eq_true.mp hall) d hdmin)) hd2

theorem w35_forallFin_of_allLTTR {n : ℕ} {P : Fin n → Prop}
    [DecidablePred P]
    (h : Nat.allLTTR n (fun k hk => decide (P ⟨k, hk⟩)) = true) :
    ∀ k : Fin n, P k := by
  intro k
  exact of_decide_eq_true ((Nat.allLTTR_eq_true.mp h) k.val k.isLt)

theorem w35_forallFin_blocks {n b q : Nat} {P : Fin n → Prop}
    (hb : 0 < b) (hn : n ≤ q * b)
    (h : ∀ j : Fin q, ∀ k : Fin b,
      ∀ hk : (j : Nat) * b + (k : Nat) < n,
        P ⟨(j : Nat) * b + (k : Nat), hk⟩) :
    ∀ i : Fin n, P i := by
  intro i
  have hj : (i : Nat) / b < q :=
    (Nat.div_lt_iff_lt_mul hb).mpr (Nat.lt_of_lt_of_le i.isLt hn)
  have hk : (i : Nat) % b < b := Nat.mod_lt _ hb
  have he : (i : Nat) / b * b + (i : Nat) % b = (i : Nat) := by
    have hh := Nat.mod_add_div (i : Nat) b
    rw [Nat.mul_comm b, Nat.add_comm] at hh
    exact hh
  have hlt : (i : Nat) / b * b + (i : Nat) % b < n := by omega
  have hh := h ⟨(i : Nat) / b, hj⟩ ⟨(i : Nat) % b, hk⟩ hlt
  have hi : (⟨(i : Nat) / b * b + (i : Nat) % b, hlt⟩ : Fin n) = i := by
    apply Fin.ext
    exact he
  exact hi ▸ hh

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_51 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 487, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 488 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 487, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
  classical
  letI : DecidablePred Nat.Prime := fun p =>
    let B : ℕ := if p < 128 * 128 then 128 else
      if p < 512 * 512 then 512 else 2048
    if h : p < B * B then
      decidable_of_iff
        ((decide (2 ≤ p) && Nat.allLTTR (min B p)
          (fun d _ => decide (2 ≤ d → ¬ d ∣ p))) = true)
        (w35_prime_bounded_bool_iff (B := B) h).symm
    else Nat.decidablePrime p
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 487, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 59, 61, 67, 79, 89, 97, 101, 103, 127, 131, 151, 157, 193, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (31, 61), (61, 487), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 488 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 488 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 488 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (1024 / 831 : ℚ) else if p = 13 then (896 / 831 : ℚ) else if p = 19 then (1052 / 973 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (8192 / 7791 : ℚ) else if p = 37 then (4997 / 4865 : ℚ) else if p = 61 then (7936 / 7791 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 487 then (7808 / 7791 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, if_false]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) →
        c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    by_cases hcI : c ∈ I
    swap
    · exfalso
      apply hne
      simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hcI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 128, G1 (13 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (13 * (k : ℕ) - 1) + 1 → 13 ≤ z) →
          1663 ≤ 13 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 128) (b := 32) (q := 4) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 1663 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 13 * k - 1 := by omega
        have hklt : k < 128 := by omega
        have harg : G1 (13 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (13 * k - 1) + 1 → 13 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 37 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 37 (hIP 37 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 61 := S3 31 (by norm_num) (by norm_num) (by decide)
        p hp 61 (hIP 61 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 526, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          19461 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 526) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 19461 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 526 := by omega
        have harg : G1 (37 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (37 * k - 1) + 1 → 37 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 487 := S3 61 (by norm_num) (by norm_num) (by decide)
        p hp 487 (hIP 487 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
    · have hfinite : ∀ k : Fin 32, G1 (487 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (487 * (k : ℕ) - 1) + 1 → 487 ≤ z) →
          15583 ≤ 487 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 15583 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 487 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (487 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (487 * k - 1) + 1 → 487 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 7351 := S3 919 (by norm_num) (by norm_num) (by decide)
        p hp 7351 (hIP 7351 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 235231 := S3 7351 (by norm_num) (by norm_num) (by decide)
        p hp 235231 (hIP 235231 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 470461 := S3 235231 (by norm_num) (by norm_num) (by decide)
        p hp 470461 (hIP 470461 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S4 470461 (by norm_num) (by norm_num) (by decide) hs p hp)
  have hIL : ∀ q ∈ I, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) →
      q ∈ ({3, 7, 19, 31, 79} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 61 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 488
    I ({3, 7, 19, 31, 79} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 499 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

end OMA.W35
