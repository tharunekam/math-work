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
theorem w35_q7841_node_54 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 74 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
  classical
  have h := w35_weighted_abund hP (by norm_num) E
    (A := ({3, 7, 13, 19, 23, 31, 37, 61, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) (fun p hp => hIP p hp)
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_53 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
  classical
  have h := w35_weighted_abund hP (by norm_num) E
    (A := ({3, 7, 13, 19, 23, 31, 37, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) (fun p hp => hIP p hp)
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_52 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
  classical
  have h := w35_weighted_abund hP (by norm_num) E
    (A := ({3, 7, 13, 19, 23, 31, 37, 61, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) (fun p hp => hIP p hp)
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_50 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 488 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 31, 43, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 488 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (1024 / 831 : ℚ) else if p = 13 then (896 / 831 : ℚ) else if p = 19 then (305 / 282 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (1024 / 975 : ℚ) else if p = 37 then (1159 / 1128 : ℚ) else if p = 61 then (992 / 975 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · have hfinite : ∀ k : Fin 122, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          4513 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 122) (b := 32) (q := 4) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 4513 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 122 := by omega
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
    · have hfinite : ∀ k : Fin 32, G1 (61 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (61 * (k : ℕ) - 1) + 1 → 61 ≤ z) →
          1951 ≤ 61 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 1951 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 61 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (61 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (61 * k - 1) + 1 → 61 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_49 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 41, 53, 71, 79, 83, 97, 139, 157, 199, 211, 229, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  let G2 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G1 c
  have hG2 : ∀ p ∈ P, G2 p := w35_lift_finite_conditions hNext hG0 hG1
  have hfinite : ∀ p : Fin 487, G2 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G2, G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 487) (b := 32) (q := 16) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 487 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG2 p hp)
  by_cases hc : 487 ∈ P
  · exact w35_q7841_node_51 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 487
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 487 := by omega
          subst he
          simp)
  · exact w35_q7841_node_50 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 487
        · exact hJ p hp h
        · have he : p = 487 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_48 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 19, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 127, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 127) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 127 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 127 ∈ P
  · exact w35_q7841_node_52 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 127
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 127 := by omega
          subst he
          simp)
  · exact w35_q7841_node_49 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 127
        · exact hJ p hp h
        · have he : p = 127 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_47 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 74 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 19, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 74 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 74 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 74 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 103, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 103) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 103 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 103 ∈ P
  · exact w35_q7841_node_53 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 103
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 103 := by omega
          subst he
          simp)
  · exact w35_q7841_node_48 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 103
        · exact hJ p hp h
        · have he : p = 103 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_46 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 62 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 17, 19, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 62 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 62 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 62 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 73, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 73) (b := 32) (q := 3) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 73 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 73 ∈ P
  · exact w35_q7841_node_54 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 73
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 73 := by omega
          subst he
          simp)
  · exact w35_q7841_node_47 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 73
        · exact hJ p hp h
        · have he : p = 73 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_45 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
  classical
  have h := w35_weighted_abund hP (by norm_num) E
    (A := ({3, 7, 13, 19, 23, 31, 37, 73, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) (fun p hp => hIP p hp)
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_44 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
  classical
  have h := w35_weighted_abund hP (by norm_num) E
    (A := ({3, 7, 13, 19, 23, 31, 37, 73, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) (fun p hp => hIP p hp)
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_43 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 37, 43, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (37, 73), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (1024 / 831 : ℚ) else if p = 13 then (896 / 831 : ℚ) else if p = 19 then (5120 / 4671 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (512 / 495 : ℚ) else if p = 37 then (4864 / 4671 : ℚ) else if p = 73 then (4736 / 4671 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · have hfinite : ∀ k : Fin 32, G1 (31 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (31 * (k : ℕ) - 1) + 1 → 31 ≤ z) →
          991 ≤ 31 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 991 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 31 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (31 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (31 * k - 1) + 1 → 31 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 73 := S3 37 (by norm_num) (by norm_num) (by decide)
        p hp 73 (hIP 73 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 128, G1 (73 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (73 * (k : ℕ) - 1) + 1 → 73 ≤ z) →
          9343 ≤ 73 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 128) (b := 32) (q := 4) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 9343 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 73 * k - 1 := by omega
        have hklt : k < 128 := by omega
        have harg : G1 (73 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (73 * k - 1) + 1 → 73 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 37 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 128
    I ({3, 7, 19, 31, 79} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_42 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 19, 23, 37, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (37, 73), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 127, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 127) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 127 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 127 ∈ P
  · exact w35_q7841_node_44 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 127
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 127 := by omega
          subst he
          simp)
  · exact w35_q7841_node_43 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 127
        · exact hJ p hp h
        · have he : p = 127 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_41 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 74 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 19, 23, 37, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (37, 73), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 74 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 74 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 74 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 103, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 103) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 103 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 103 ∈ P
  · exact w35_q7841_node_45 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 103
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 103 := by omega
          subst he
          simp)
  · exact w35_q7841_node_42 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 103
        · exact hJ p hp h
        · have he : p = 103 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_40 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 7927, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 7928 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 7927, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 7927, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 89, 101, 103, 127, 139, 157, 163, 199, 211, 229, 241, 283, 919, 991, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (31, 991), (79, 157), (103, 823), (157, 313), (919, 7351), (991, 7927), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 7928 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 7928 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 7928 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (133632 / 107401 : ℚ) else if p = 13 then (16704 / 15343 : ℚ) else if p = 19 then (2540 / 2349 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (1052672 / 1018619 : ℚ) else if p = 37 then (2413 / 2349 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (108576 / 107401 : ℚ) else if p = 127 then (36864 / 36575 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 823 then (107532 / 107401 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 991 then (1019776 / 1018619 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 7927 then (1018748 / 1018619 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 37 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 37 (hIP 37 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 991 := S3 31 (by norm_num) (by norm_num) (by decide)
        p hp 991 (hIP 991 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 254, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          9397 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 254) (b := 32) (q := 8) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 9397 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 254 := by omega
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
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 823 := S3 103 (by norm_num) (by norm_num) (by decide)
        p hp 823 (hIP 823 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 576, G1 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          73151 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 576) (b := 32) (q := 18) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 73151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 576 := by omega
        have harg : G1 (127 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
    · have hfinite : ∀ k : Fin 522, G1 (823 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (823 * (k : ℕ) - 1) + 1 → 823 ≤ z) →
          429605 ≤ 823 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 522) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 429605 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 823 * k - 1 := by omega
        have hklt : k < 522 := by omega
        have harg : G1 (823 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (823 * k - 1) + 1 → 823 ≤ z := by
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
    · obtain rfl : p = 7927 := S3 991 (by norm_num) (by norm_num) (by decide)
        p hp 7927 (hIP 7927 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 235231 := S3 7351 (by norm_num) (by norm_num) (by decide)
        p hp 235231 (hIP 235231 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 514, G1 (7927 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (7927 * (k : ℕ) - 1) + 1 → 7927 ≤ z) →
          4074477 ≤ 7927 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 514) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 4074477 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 7927 * k - 1 := by omega
        have hklt : k < 514 := by omega
        have harg : G1 (7927 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (7927 * k - 1) + 1 → 7927 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 470461 := S3 235231 (by norm_num) (by norm_num) (by decide)
        p hp 470461 (hIP 470461 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S4 470461 (by norm_num) (by norm_num) (by decide) hs p hp)
  have hIL : ∀ q ∈ I, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) →
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 103 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 991 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 7928
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 7928 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_39 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 7928 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 101, 103, 107, 109, 127, 139, 151, 157, 163, 199, 211, 229, 283, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (31, 991), (79, 157), (103, 823), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 7928 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 7928 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 7928 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (133632 / 107401 : ℚ) else if p = 13 then (16704 / 15343 : ℚ) else if p = 19 then (2540 / 2349 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (133632 / 129325 : ℚ) else if p = 37 then (2413 / 2349 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (108576 / 107401 : ℚ) else if p = 127 then (36864 / 36575 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 823 then (107532 / 107401 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 991 then (129456 / 129325 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 37 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 37 (hIP 37 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 991 := S3 31 (by norm_num) (by norm_num) (by decide)
        p hp 991 (hIP 991 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 254, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          9397 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 254) (b := 32) (q := 8) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 9397 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 254 := by omega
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
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 823 := S3 103 (by norm_num) (by norm_num) (by decide)
        p hp 823 (hIP 823 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 576, G1 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          73151 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 576) (b := 32) (q := 18) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 73151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 576 := by omega
        have harg : G1 (127 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
    · have hfinite : ∀ k : Fin 522, G1 (823 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (823 * (k : ℕ) - 1) + 1 → 823 ≤ z) →
          429605 ≤ 823 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 522) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 429605 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 823 * k - 1 := by omega
        have hklt : k < 522 := by omega
        have harg : G1 (823 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (823 * k - 1) + 1 → 823 ≤ z := by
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
    · have hfinite : ∀ k : Fin 522, G1 (991 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (991 * (k : ℕ) - 1) + 1 → 991 ≤ z) →
          517301 ≤ 991 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 522) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 517301 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 991 * k - 1 := by omega
        have hklt : k < 522 := by omega
        have harg : G1 (991 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (991 * k - 1) + 1 → 991 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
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
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 103 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 7928
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 7928 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_38 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 992 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 991, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 137, 139, 149, 151, 157, 163, 167, 173, 181, 191, 193, 199, 223, 227, 229, 233, 239, 251, 257, 263, 281, 293, 311, 313, 331, 349, 353, 359, 383, 409, 419, 431, 433, 439, 467, 499, 503, 521, 541, 547, 563, 571, 577, 587, 593, 601, 607, 613, 617, 619, 661, 677, 683, 691, 701, 727, 743, 751, 769, 797, 811, 827, 829, 853, 859, 877, 887, 911, 919, 937, 967, 977, 983, 997, 1009, 1013, 1061, 1069, 1091, 1151, 1163, 1171, 1181, 1237, 1277, 1279, 1297, 1307, 1361, 1399, 1429, 1459, 1481, 1511, 1523, 1531, 1553, 1607, 1609, 1613, 1627, 1637, 1657, 1721, 1759, 1811, 1867, 1877, 1901, 1931, 2011, 2029, 2089, 2131, 2137, 2179, 2221, 2281, 2311, 2467, 2539, 2551, 2557, 2617, 2707, 2719, 2791, 2851, 3019, 3037, 3061, 3067, 3109, 3169, 3181, 3187, 3319, 3331, 3391, 3499, 3529, 3607, 3697, 3709, 3739, 3769, 3877, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (31, 991), (79, 157), (103, 823), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 992 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 992 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 992 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  let G2 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G1 c
  have hG2 : ∀ p ∈ P, G2 p := w35_lift_finite_conditions hNext hG0 hG1
  let G3 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G2 c
  have hG3 : ∀ p ∈ P, G3 p := w35_lift_finite_conditions hNext hG0 hG2
  have hfinite : ∀ p : Fin 7927, G3 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G3, G2, G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 7927) (b := 32) (q := 248) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 7927 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG3 p hp)
  by_cases hc : 7927 ∈ P
  · exact w35_q7841_node_40 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 7927
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 7927 := by omega
          subst he
          simp)
  · exact w35_q7841_node_39 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 7927
        · exact hJ p hp h
        · have he : p = 7927 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_37 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 992 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 97, 101, 103, 127, 139, 157, 163, 199, 211, 229, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (79, 157), (103, 823), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 992 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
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
    (p < 992 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 992 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (131584 / 105755 : ℚ) else if p = 13 then (115136 / 105755 : ℚ) else if p = 19 then (2540 / 2349 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (592 / 573 : ℚ) else if p = 37 then (2413 / 2349 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (8224 / 8135 : ℚ) else if p = 127 then (33280 / 33019 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 823 then (105884 / 105755 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 37 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 37 (hIP 37 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 74, G1 (31 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (31 * (k : ℕ) - 1) + 1 → 31 ≤ z) →
          2293 ≤ 31 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 74) (b := 32) (q := 3) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 2293 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 31 * k - 1 := by omega
        have hklt : k < 74 := by omega
        have harg : G1 (31 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (31 * k - 1) + 1 → 31 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 254, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          9397 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 254) (b := 32) (q := 8) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 9397 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 254 := by omega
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
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 823 := S3 103 (by norm_num) (by norm_num) (by decide)
        p hp 823 (hIP 823 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 520, G1 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          66039 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 520) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 66039 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 520 := by omega
        have harg : G1 (127 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
    · have hfinite : ∀ k : Fin 514, G1 (823 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (823 * (k : ℕ) - 1) + 1 → 823 ≤ z) →
          423021 ≤ 823 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 514) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 423021 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 823 * k - 1 := by omega
        have hklt : k < 514 := by omega
        have harg : G1 (823 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (823 * k - 1) + 1 → 823 ≤ z := by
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
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 103 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 992
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 1249 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_36 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 824 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 823, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 19, 23, 79, 103, 157, 227, 439, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (79, 157), (103, 823), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 824 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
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
    (p < 824 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 824 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 991, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 991) (b := 32) (q := 31) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 991 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 991 ∈ P
  · exact w35_q7841_node_38 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 991
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 991 := by omega
          subst he
          simp)
  · exact w35_q7841_node_37 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 991
        · exact hJ p hp h
        · have he : p = 991 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_35 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 824 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 67, 71, 73, 79, 97, 101, 103, 127, 157, 211, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 824 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 824 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 824 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (8192 / 6591 : ℚ) else if p = 13 then (7168 / 6591 : ℚ) else if p = 19 then (412 / 381 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (512 / 495 : ℚ) else if p = 37 then (1957 / 1905 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (512 / 507 : ℚ) else if p = 127 then (33280 / 33019 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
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
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 37 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 37 (hIP 37 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 32, G1 (31 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (31 * (k : ℕ) - 1) + 1 → 31 ≤ z) →
          991 ≤ 31 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 991 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 31 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (31 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (31 * k - 1) + 1 → 31 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 206, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          7621 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 206) (b := 32) (q := 7) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 7621 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 206 := by omega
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
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 128, G1 (103 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (103 * (k : ℕ) - 1) + 1 → 103 ≤ z) →
          13183 ≤ 103 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 128) (b := 32) (q := 4) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 13183 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 103 * k - 1 := by omega
        have hklt : k < 128 := by omega
        have harg : G1 (103 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (103 * k - 1) + 1 → 103 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 520, G1 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          66039 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 520) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 66039 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 520 := by omega
        have harg : G1 (127 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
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
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 824
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 1249 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_34 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 41, 47, 53, 61, 71, 79, 83, 97, 131, 137, 139, 157, 173, 197, 199, 211, 229, 271, 307, 331, 337, 367, 379, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  let G2 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G1 c
  have hG2 : ∀ p ∈ P, G2 p := w35_lift_finite_conditions hNext hG0 hG1
  have hfinite : ∀ p : Fin 823, G2 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G2, G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 823) (b := 32) (q := 26) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 823 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG2 p hp)
  by_cases hc : 823 ∈ P
  · exact w35_q7841_node_36 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 823
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 823 := by omega
          subst he
          simp)
  · exact w35_q7841_node_35 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 823
        · exact hJ p hp h
        · have he : p = 823 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_33 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 19, 23, 31, 41, 43, 61, 67, 79, 97, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (512 / 411 : ℚ) else if p = 13 then (448 / 411 : ℚ) else if p = 19 then (412 / 381 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (512 / 495 : ℚ) else if p = 37 then (1957 / 1905 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (416 / 411 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 37 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 37 (hIP 37 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 32, G1 (31 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (31 * (k : ℕ) - 1) + 1 → 31 ≤ z) →
          991 ≤ 31 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 991 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 31 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (31 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (31 * k - 1) + 1 → 31 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 206, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          7621 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 206) (b := 32) (q := 7) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 7621 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 206 := by omega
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
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G1 (103 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (103 * (k : ℕ) - 1) + 1 → 103 ≤ z) →
          823 ≤ 103 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 823 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 103 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G1 (103 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (103 * k - 1) + 1 → 103 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 128
    I ({3, 7, 19, 31, 79} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_32 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 103, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 13, 19, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 127, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 127) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 127 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 127 ∈ P
  · exact w35_q7841_node_34 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 127
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 127 := by omega
          subst he
          simp)
  · exact w35_q7841_node_33 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 127
        · exact hJ p hp h
        · have he : p = 127 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_31 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 31, 41, 43, 59, 61, 67, 79, 97, 103, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (1024 / 831 : ℚ) else if p = 13 then (896 / 831 : ℚ) else if p = 19 then (2540 / 2349 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (512 / 495 : ℚ) else if p = 37 then (2413 / 2349 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · have hfinite : ∀ k : Fin 32, G1 (31 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (31 * (k : ℕ) - 1) + 1 → 31 ≤ z) →
          991 ≤ 31 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 991 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 31 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (31 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (31 * k - 1) + 1 → 31 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 254, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          9397 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 254) (b := 32) (q := 8) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 9397 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 254 := by omega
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
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 104
    I ({3, 7, 19, 31, 79} : Finset ℕ) ({127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_30 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 74 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 19, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 74 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 74 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 74 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 103, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 103) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 103 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 103 ∈ P
  · exact w35_q7841_node_32 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 103
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 103 := by omega
          subst he
          simp)
  · exact w35_q7841_node_31 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 103
        · exact hJ p hp h
        · have he : p = 103 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_29 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 62 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 17, 19, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 62 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 62 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 62 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 73, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 73) (b := 32) (q := 3) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 73 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 73 ∈ P
  · exact w35_q7841_node_41 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 73
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 73 := by omega
          subst he
          simp)
  · exact w35_q7841_node_30 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 73
        · exact hJ p hp h
        · have he : p = 73 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_28 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 38 → p ∈ ({3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 19, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 38 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 38 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 38 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 61, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 61) (b := 32) (q := 2) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 61 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 61 ∈ P
  · exact w35_q7841_node_46 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 61
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 61 := by omega
          subst he
          simp)
  · exact w35_q7841_node_29 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 61
        · exact hJ p hp h
        · have he : p = 61 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_27 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 487, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 488 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 487, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 487, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 61, 71, 73, 79, 101, 103, 127, 157, 211, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 151), (23, 919), (31, 61), (61, 487), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 488 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (512 / 411 : ℚ) else if p = 13 then (448 / 411 : ℚ) else if p = 19 then (512 / 483 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (8192 / 7791 : ℚ) else if p = 61 then (7936 / 7791 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (416 / 411 : ℚ) else if p = 127 then (33024 / 32765 : ℚ) else if p = 151 then (2432 / 2415 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 487 then (7808 / 7791 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 151 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 151 (hIP 151 (by simp)) hd (by norm_num)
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
    · obtain rfl : p = 487 := S3 61 (by norm_num) (by norm_num) (by decide)
        p hp 487 (hIP 487 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G1 (103 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (103 * (k : ℕ) - 1) + 1 → 103 ≤ z) →
          823 ≤ 103 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 823 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 103 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G1 (103 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (103 * k - 1) + 1 → 103 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 516, G1 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          65531 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 516) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 65531 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 516 := by omega
        have harg : G1 (127 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 32, G1 (151 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (151 * (k : ℕ) - 1) + 1 → 151 ≤ z) →
          4831 ≤ 151 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 4831 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 151 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (151 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (151 * k - 1) + 1 → 151 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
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
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 61 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 488
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_26 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 488 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 61, 71, 73, 79, 101, 103, 127, 157, 211, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 151), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 488 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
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
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (512 / 411 : ℚ) else if p = 13 then (448 / 411 : ℚ) else if p = 19 then (512 / 483 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (1024 / 975 : ℚ) else if p = 61 then (992 / 975 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (416 / 411 : ℚ) else if p = 127 then (33024 / 32765 : ℚ) else if p = 151 then (2432 / 2415 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 151 := S3 19 (by norm_num) (by norm_num) (by decide)
        p hp 151 (hIP 151 (by simp)) hd (by norm_num)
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
    · have hfinite : ∀ k : Fin 32, G1 (61 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (61 * (k : ℕ) - 1) + 1 → 61 ≤ z) →
          1951 ≤ 61 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 1951 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 61 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (61 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (61 * k - 1) + 1 → 61 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G1 (103 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (103 * (k : ℕ) - 1) + 1 → 103 ≤ z) →
          823 ≤ 103 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 823 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 103 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G1 (103 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (103 * k - 1) + 1 → 103 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 516, G1 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          65531 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 516) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 65531 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 516 := by omega
        have harg : G1 (127 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 32, G1 (151 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (151 * (k : ℕ) - 1) + 1 → 151 ≤ z) →
          4831 ≤ 151 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 4831 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 151 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (151 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (151 * k - 1) + 1 → 151 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 488
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_25 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 152 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 151, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 41, 53, 71, 79, 83, 97, 139, 157, 199, 211, 229, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (19, 151), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 152 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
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
    (p < 152 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 152 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  let G2 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G1 c
  have hG2 : ∀ p ∈ P, G2 p := w35_lift_finite_conditions hNext hG0 hG1
  have hfinite : ∀ p : Fin 487, G2 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G2, G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 487) (b := 32) (q := 16) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 487 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG2 p hp)
  by_cases hc : 487 ∈ P
  · exact w35_q7841_node_27 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 487
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 487 := by omega
          subst he
          simp)
  · exact w35_q7841_node_26 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 487
        · exact hJ p hp h
        · have he : p = 487 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_24 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 152 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 53, 61, 71, 73, 79, 101, 103, 127, 157, 211, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 152 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 152 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 152 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  let G2 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G1 c
  have hG2 : ∀ p ∈ P, G2 p := w35_lift_finite_conditions hNext hG0 hG1
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (512 / 411 : ℚ) else if p = 13 then (448 / 411 : ℚ) else if p = 19 then (320 / 303 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (256 / 243 : ℚ) else if p = 61 then (248 / 243 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (416 / 411 : ℚ) else if p = 127 then (16448 / 16319 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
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
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 32, G2 (19 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (19 * (k : ℕ) - 1) + 1 → 19 ≤ z) →
          607 ≤ 19 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 607 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 19 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G2 (19 * k - 1) := by simpa only [← hpEq] using hG2 p hp
        have hmin' : ∀ z ∈ C, z ∣ (19 * k - 1) + 1 → 19 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 61 := S3 31 (by norm_num) (by norm_num) (by decide)
        p hp 61 (hIP 61 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G2 (61 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (61 * (k : ℕ) - 1) + 1 → 61 ≤ z) →
          487 ≤ 61 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 487 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 61 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G2 (61 * k - 1) := by simpa only [← hpEq] using hG2 p hp
        have hmin' : ∀ z ∈ C, z ∣ (61 * k - 1) + 1 → 61 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G2 (103 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (103 * (k : ℕ) - 1) + 1 → 103 ≤ z) →
          823 ≤ 103 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 823 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 103 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G2 (103 * k - 1) := by simpa only [← hpEq] using hG2 p hp
        have hmin' : ∀ z ∈ C, z ∣ (103 * k - 1) + 1 → 103 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 514, G2 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          65277 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 514) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 65277 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 514 := by omega
        have harg : G2 (127 * k - 1) := by simpa only [← hpEq] using hG2 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 152
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_23 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 103, 127, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 13, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 151, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 151) (b := 32) (q := 5) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 151 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 151 ∈ P
  · exact w35_q7841_node_25 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 151
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 151 := by omega
          subst he
          simp)
  · exact w35_q7841_node_24 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 151
        · exact hJ p hp h
        · have he : p = 151 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_22 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 13, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (512 / 411 : ℚ) else if p = 13 then (448 / 411 : ℚ) else if p = 19 then (16 / 15 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (256 / 243 : ℚ) else if p = 61 then (248 / 243 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (416 / 411 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (19 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (19 * (k : ℕ) - 1) + 1 → 19 ≤ z) →
          151 ≤ 19 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 19 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (19 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (19 * k - 1) + 1 → 19 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 61 := S3 31 (by norm_num) (by norm_num) (by decide)
        p hp 61 (hIP 61 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (61 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (61 * (k : ℕ) - 1) + 1 → 61 ≤ z) →
          487 ≤ 61 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 487 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 61 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (61 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (61 * k - 1) + 1 → 61 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (103 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (103 * (k : ℕ) - 1) + 1 → 103 ≤ z) →
          823 ≤ 103 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 823 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 103 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (103 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (103 * k - 1) + 1 → 103 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 128
    I ({3, 7, 19, 31, 79} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_21 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 103, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 13, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 127, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 127) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 127 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 127 ∈ P
  · exact w35_q7841_node_23 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 127
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 127 := by omega
          subst he
          simp)
  · exact w35_q7841_node_22 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 127
        · exact hJ p hp h
        · have he : p = 127 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_20 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 127, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 127, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 61, 71, 73, 79, 101, 103, 127, 157, 211, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  let G2 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G1 c
  have hG2 : ∀ p ∈ P, G2 p := w35_lift_finite_conditions hNext hG0 hG1
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (1024 / 831 : ℚ) else if p = 13 then (896 / 831 : ℚ) else if p = 19 then (16 / 15 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (256 / 243 : ℚ) else if p = 61 then (248 / 243 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 127 then (16448 / 16319 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 128, G2 (13 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (13 * (k : ℕ) - 1) + 1 → 13 ≤ z) →
          1663 ≤ 13 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 128) (b := 32) (q := 4) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 1663 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 13 * k - 1 := by omega
        have hklt : k < 128 := by omega
        have harg : G2 (13 * k - 1) := by simpa only [← hpEq] using hG2 p hp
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
    · have hfinite : ∀ k : Fin 8, G2 (19 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (19 * (k : ℕ) - 1) + 1 → 19 ≤ z) →
          151 ≤ 19 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 19 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G2 (19 * k - 1) := by simpa only [← hpEq] using hG2 p hp
        have hmin' : ∀ z ∈ C, z ∣ (19 * k - 1) + 1 → 19 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 61 := S3 31 (by norm_num) (by norm_num) (by decide)
        p hp 61 (hIP 61 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G2 (61 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (61 * (k : ℕ) - 1) + 1 → 61 ≤ z) →
          487 ≤ 61 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 487 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 61 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G2 (61 * k - 1) := by simpa only [← hpEq] using hG2 p hp
        have hmin' : ∀ z ∈ C, z ∣ (61 * k - 1) + 1 → 61 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 514, G2 (127 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (127 * (k : ℕ) - 1) + 1 → 127 ≤ z) →
          65277 ≤ 127 * (k : ℕ) - 1 := by
        dsimp only [G2, G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 514) (b := 32) (q := 17) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 65277 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 127 * k - 1 := by omega
        have hklt : k < 514 := by omega
        have harg : G2 (127 * k - 1) := by simpa only [← hpEq] using hG2 p hp
        have hmin' : ∀ z ∈ C, z ∣ (127 * k - 1) + 1 → 127 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
      q ∈ ({3, 7, 19, 31, 79, 127} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 128
    I ({3, 7, 19, 31, 79, 127} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_19 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 128 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 23, 31, 43, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 128 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 128 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 128 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (1024 / 831 : ℚ) else if p = 13 then (896 / 831 : ℚ) else if p = 19 then (16 / 15 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (256 / 243 : ℚ) else if p = 61 then (248 / 243 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · have hfinite : ∀ k : Fin 8, G1 (19 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (19 * (k : ℕ) - 1) + 1 → 19 ≤ z) →
          151 ≤ 19 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 19 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G1 (19 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (19 * k - 1) + 1 → 19 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 61 := S3 31 (by norm_num) (by norm_num) (by decide)
        p hp 61 (hIP 61 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G1 (61 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (61 * (k : ℕ) - 1) + 1 → 61 ≤ z) →
          487 ≤ 61 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 487 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 61 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G1 (61 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (61 * k - 1) + 1 → 61 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 128
    I ({3, 7, 19, 31, 79} : Finset ℕ) (∅ : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_18 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 127, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 127) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 127 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 127 ∈ P
  · exact w35_q7841_node_20 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 127
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 127 := by omega
          subst he
          simp)
  · exact w35_q7841_node_19 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 127
        · exact hJ p hp h
        · have he : p = 127 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_17 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 62 → p ∈ ({3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 61, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 17, 23, 31, 37, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (31, 61), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 62 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 62 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 62 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 103, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 103) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 103 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 103 ∈ P
  · exact w35_q7841_node_21 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 103
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 103 := by omega
          subst he
          simp)
  · exact w35_q7841_node_18 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 103
        · exact hJ p hp h
        · have he : p = 103 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_16 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 79, 103, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 79, 103, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 13, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (13, 103), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (512 / 411 : ℚ) else if p = 13 then (448 / 411 : ℚ) else if p = 19 then (16 / 15 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (512 / 495 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 103 then (416 / 411 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 103 := S3 13 (by norm_num) (by norm_num) (by decide)
        p hp 103 (hIP 103 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (19 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (19 * (k : ℕ) - 1) + 1 → 19 ≤ z) →
          151 ≤ 19 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 19 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (19 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (19 * k - 1) + 1 → 19 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 32, G0 (31 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (31 * (k : ℕ) - 1) + 1 → 31 ≤ z) →
          991 ≤ 31 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 991 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 31 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G0 (31 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (31 * k - 1) + 1 → 31 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (103 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (103 * (k : ℕ) - 1) + 1 → 103 ≤ z) →
          823 ≤ 103 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 823 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 103 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (103 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (103 * k - 1) + 1 → 103 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · simp
    · exact absurd (hl 13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 104
    I ({3, 7, 19, 31, 79} : Finset ℕ) ({127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_15 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 104 → p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 17, 23, 43, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 104 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 104 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 104 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (1024 / 831 : ℚ) else if p = 13 then (896 / 831 : ℚ) else if p = 19 then (16 / 15 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 31 then (512 / 495 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · have hfinite : ∀ k : Fin 8, G1 (19 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (19 * (k : ℕ) - 1) + 1 → 19 ≤ z) →
          151 ≤ 19 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 19 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G1 (19 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (19 * k - 1) + 1 → 19 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 32, G1 (31 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (31 * (k : ℕ) - 1) + 1 → 31 ≤ z) →
          991 ≤ 31 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 32) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 991 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 31 * k - 1 := by omega
        have hklt : k < 32 := by omega
        have harg : G1 (31 * k - 1) := by simpa only [← hpEq] using hG1 p hp
        have hmin' : ∀ z ∈ C, z ∣ (31 * k - 1) + 1 → 31 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 104
    I ({3, 7, 19, 31, 79} : Finset ℕ) ({127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_14 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 62 → p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 17, 23, 37, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 62 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 62 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 62 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 103, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 103) (b := 32) (q := 4) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 103 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 103 ∈ P
  · exact w35_q7841_node_16 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 103
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 103 := by omega
          subst he
          simp)
  · exact w35_q7841_node_15 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 103
        · exact hJ p hp h
        · have he : p = 103 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_13 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 38 → p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 38 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 38 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 38 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 61, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 61) (b := 32) (q := 2) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 61 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 61 ∈ P
  · exact w35_q7841_node_17 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 61
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 61 := by omega
          subst he
          simp)
  · exact w35_q7841_node_14 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 61
        · exact hJ p hp h
        · have he : p = 61 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_12 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 32 → p ∈ ({3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 31, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 32 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 32 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 32 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 37, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 37) (b := 32) (q := 2) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 37 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 37 ∈ P
  · exact w35_q7841_node_28 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 37
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 37 := by omega
          subst he
          simp)
  · exact w35_q7841_node_13 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 37
        · exact hJ p hp h
        · have he : p = 37 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_11 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 74 → p ∈ ({3, 7, 13, 19, 23, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 37, 73, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 13, 19, 23, 29, 37, 43, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (37, 73), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 74 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 74 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 74 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (64 / 51 : ℚ) else if p = 13 then (56 / 51 : ℚ) else if p = 19 then (5120 / 4671 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 37 then (4864 / 4671 : ℚ) else if p = 73 then (4736 / 4671 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (13 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (13 * (k : ℕ) - 1) + 1 → 13 ≤ z) →
          103 ≤ 13 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 103 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 13 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (13 * k - 1) := by simpa only [← hpEq] using hG0 p hp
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
    · obtain rfl : p = 73 := S3 37 (by norm_num) (by norm_num) (by decide)
        p hp 73 (hIP 73 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 128, G0 (73 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (73 * (k : ℕ) - 1) + 1 → 73 ≤ z) →
          9343 ≤ 73 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 128) (b := 32) (q := 4) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 9343 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 73 * k - 1 := by omega
        have hklt : k < 128 := by omega
        have harg : G0 (73 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (73 * k - 1) + 1 → 73 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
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
      q ∈ ({3, 7, 19, 79} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 37 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 74
    I ({3, 7, 19, 79} : Finset ℕ) ({127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_10 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 74 → p ∈ ({3, 7, 13, 19, 23, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 37, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 13, 19, 23, 31, 41, 43, 61, 67, 79, 97, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 74 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 74 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 74 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (64 / 51 : ℚ) else if p = 13 then (56 / 51 : ℚ) else if p = 19 then (412 / 381 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 37 then (1957 / 1905 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G1 (13 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (13 * (k : ℕ) - 1) + 1 → 13 ≤ z) →
          103 ≤ 13 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 103 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 13 * k - 1 := by omega
        have hklt : k < 8 := by omega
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
    · have hfinite : ∀ k : Fin 206, G1 (37 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (37 * (k : ℕ) - 1) + 1 → 37 ≤ z) →
          7621 ≤ 37 * (k : ℕ) - 1 := by
        dsimp only [G1, G0, I, C, D]
        refine w35_forallFin_blocks (n := 206) (b := 32) (q := 7) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 7621 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 37 * k - 1 := by omega
        have hklt : k < 206 := by omega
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
    · obtain rfl : p = 157 := S3 79 (by norm_num) (by norm_num) (by decide)
        p hp 157 (hIP 157 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 313 := S3 157 (by norm_num) (by norm_num) (by decide)
        p hp 313 (hIP 313 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)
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
      q ∈ ({3, 7, 19, 79} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 74
    I ({3, 7, 19, 79} : Finset ℕ) ({127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_9 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 38 → p ∈ ({3, 7, 13, 19, 23, 37, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 37, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 11, 17, 19, 23, 31, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (19, 37), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 38 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 38 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 38 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  let G1 : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G0 c
  have hG1 : ∀ p ∈ P, G1 p := w35_lift_finite_conditions hNext hG0 hG0
  have hfinite : ∀ p : Fin 73, G1 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G1, G0, I, C, D]
    refine w35_forallFin_blocks (n := 73) (b := 32) (q := 3) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 73 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG1 p hp)
  by_cases hc : 73 ∈ P
  · exact w35_q7841_node_11 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 73
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 73 := by omega
          subst he
          simp)
  · exact w35_q7841_node_10 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 73
        · exact hJ p hp h
        · have he : p = 73 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_8 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 38 → p ∈ ({3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 38 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 38 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 38 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (64 / 51 : ℚ) else if p = 13 then (56 / 51 : ℚ) else if p = 19 then (16 / 15 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (13 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (13 * (k : ℕ) - 1) + 1 → 13 ≤ z) →
          103 ≤ 13 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 103 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 13 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (13 * k - 1) := by simpa only [← hpEq] using hG0 p hp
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
    · have hfinite : ∀ k : Fin 8, G0 (19 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (19 * (k : ℕ) - 1) + 1 → 19 ≤ z) →
          151 ≤ 19 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 151 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 19 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (19 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (19 * k - 1) + 1 → 19 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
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
      q ∈ ({3, 7, 19, 79} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 38
    I ({3, 7, 19, 79} : Finset ℕ) ({127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 3 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_7 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 32 → p ∈ ({3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 32 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 32 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 32 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 37, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 37) (b := 32) (q := 2) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 37 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 37 ∈ P
  · exact w35_q7841_node_9 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 37
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 37 := by omega
          subst he
          simp)
  · exact w35_q7841_node_8 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 37
        · exact hJ p hp h
        · have he : p = 37 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_6 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 20 → p ∈ ({3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 19, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 20 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 3 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 20 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 3) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 20 3 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 31, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 31) (b := 32) (q := 1) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 31 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 31 ∈ P
  · exact w35_q7841_node_12 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 31
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 31 := by omega
          subst he
          simp)
  · exact w35_q7841_node_7 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 31
        · exact hJ p hp h
        · have he : p = 31 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_5 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 20 → p ∈ ({3, 7, 13, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 20 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 2 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 20 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 2) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 20 2 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (64 / 51 : ℚ) else if p = 13 then (56 / 51 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 13 := S3 7 (by norm_num) (by norm_num) (by decide)
        p hp 13 (hIP 13 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 8, G0 (13 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (13 * (k : ℕ) - 1) + 1 → 13 ≤ z) →
          103 ≤ 13 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 8) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 103 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 13 * k - 1 := by omega
        have hklt : k < 8 := by omega
        have harg : G0 (13 * k - 1) := by simpa only [← hpEq] using hG0 p hp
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
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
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
      q ∈ ({3, 7, 79} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 20
    I ({3, 7, 79} : Finset ℕ) ({31, 127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 2 hc5 199 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_4 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 13, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 14 → p ∈ ({3, 7, 13, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 13, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (7, 13), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 14 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 2 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 14 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 2) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 14 2 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 19, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 19) (b := 32) (q := 1) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 19 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 19 ∈ P
  · exact w35_q7841_node_6 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 19
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 19 := by omega
          subst he
          simp)
  · exact w35_q7841_node_5 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 19
        · exact hJ p hp h
        · have he : p = 19 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_3 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 14 → p ∈ ({3, 7, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 7, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 14 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 2 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 14 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 2) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 14 2 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 7 then (80 / 69 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · have hfinite : ∀ k : Fin 20, G0 (7 * (k : ℕ) - 1) →
          (∀ z ∈ C, z ∣ (7 * (k : ℕ) - 1) + 1 → 7 ≤ z) →
          139 ≤ 7 * (k : ℕ) - 1 := by
        dsimp only [G0, I, C, D]
        refine w35_forallFin_blocks (n := 20) (b := 32) (q := 1) (by decide) (by decide) ?_
        intro j
        fin_cases j <;> dsimp only <;>
          apply w35_forallFin_of_allLTTR <;> decide +kernel
      have hpge : 139 ≤ p := by
        by_contra hlt
        obtain ⟨k, hk⟩ := hd
        have hpEq : p = 7 * k - 1 := by omega
        have hklt : k < 20 := by omega
        have harg : G0 (7 * k - 1) := by simpa only [← hpEq] using hG0 p hp
        have hmin' : ∀ z ∈ C, z ∣ (7 * k - 1) + 1 → 7 ≤ z := by
          intro z hz hzdiv
          obtain ⟨hzp, hz2, hz5⟩ := hC z hz
          apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
          simpa only [← hpEq] using hzdiv
        have hbound := hfinite ⟨k, hklt⟩ harg hmin'
        omega
      refine step_ge (by norm_num) hpge (hB p hp).2 ?_
      rw [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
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
      q ∈ ({3, 7, 79} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 14
    I ({3, 7, 79} : Finset ℕ) ({31, 127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 2 hc5 19 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_2 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 7, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 8 → p ∈ ({3, 7, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 7, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 8 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 2 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 8 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 2) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 8 2 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 13, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 13) (b := 32) (q := 1) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 13 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 13 ∈ P
  · exact w35_q7841_node_4 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 13
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 13 := by omega
          subst he
          simp)
  · exact w35_q7841_node_3 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 13
        · exact hJ p hp h
        · have he : p = 13 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_1 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 8 → p ∈ ({3, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 8 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 2 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 8 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 2) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 8 2 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then (655360 / 470461 : ℚ) else if p = 23 then (491520 / 470461 : ℚ) else if p = 79 then (320 / 313 : ℚ) else if p = 157 then (316 / 313 : ℚ) else if p = 313 then (314 / 313 : ℚ) else if p = 919 then (471040 / 470461 : ℚ) else if p = 7351 then (470528 / 470461 : ℚ) else if p = 235231 then (470464 / 470461 : ℚ) else if p = 470461 then (470462 / 470461 : ℚ) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8⟩ := hpI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, if_false]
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
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8⟩ := hcI
      rw [hβ]
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : p = 23 := S3 3 (by norm_num) (by norm_num) (by decide)
        p hp 23 (hIP 23 (by simp)) hd (by norm_num)
      simp only [hβ]
      norm_num
    · obtain rfl : p = 919 := S3 23 (by norm_num) (by norm_num) (by decide)
        p hp 919 (hIP 919 (by simp)) hd (by norm_num)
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
      q ∈ ({3, 79} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact absurd (hl 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · simp
    · exact absurd (hl 79 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 157 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 919 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 7351 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hl 235231 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hX := w35_master5_even hP hP5 E hN5 β hB h4 8
    I ({3, 79} : Finset ℕ) ({31, 127} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) 2 hc5 19 (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_0 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)
    (hIP : ∀ p ∈ ({3, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < 3 → p ∈ ({3, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ)) : False := by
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
  let I : Finset ℕ := {3, 23, 79, 157, 313, 919, 7351, 235231, 470461}
  let C : Finset ℕ := {3, 23, 79, 157, 919, 7351, 235231}
  let D : Finset (ℕ × ℕ) := {(3, 23), (23, 919), (79, 157), (157, 313), (919, 7351), (7351, 235231), (235231, 470461)}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < 3 → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [I, Finset.mem_insert, Finset.mem_singleton]
  have hc5 : 5 ^ 2 ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < 3 → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - 2) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D 3 2 hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
  have hfinite : ∀ p : Fin 7, G0 (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [G0, I, C, D]
    refine w35_forallFin_blocks (n := 7) (b := 32) (q := 1) (by decide) (by decide) ?_
    intro j
    fin_cases j <;> dsimp only <;>
      apply w35_forallFin_of_allLTTR <;> decide +kernel
  have hJ : ∀ p ∈ P, p < 7 → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG0 p hp)
  by_cases hc : 7 ∈ P
  · exact w35_q7841_node_2 hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < 7
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = 7 := by omega
          subst he
          simp)
  · exact w35_q7841_node_1 hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < 7
        · exact hJ p hp h
        · have he : p = 7 := by omega
          subst he
          exact absurd hp hc)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_q7841_core {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1) :
    470461 ∣ 2 ^ m + 1 ∧
      ∀ p ∈ ({3, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P := by
  obtain ⟨S1, S2, _, _, _, _, S7, _⟩ := facts hP (hK5 4) E
  have hs : 470461 ∣ 2 ^ m + 1 :=
    (show 470461 ∣ 2 ^ (2 * 7841) + 1 from by decide +kernel).trans hd
  have g470461 := S2 470461 (by norm_num) (by norm_num) (by decide) hs
  have g235231 := S1 235231 (by norm_num) (by norm_num) (by decide) 470461 g470461 (by norm_num)
  have g7351 := S1 7351 (by norm_num) (by norm_num) (by decide) 235231 g235231 (by norm_num)
  have g919 := S1 919 (by norm_num) (by norm_num) (by decide) 7351 g7351 (by norm_num)
  have g23 := S1 23 (by norm_num) (by norm_num) (by decide) 919 g919 (by norm_num)
  have g3 := S1 3 (by norm_num) (by norm_num) (by decide) 23 g23 (by norm_num)
  have g313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have g157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 g313 (by norm_num)
  have g79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 g157 (by norm_num)
  refine ⟨hs, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem w35_k_q7841 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨hN5, h32⟩ := w35_q7841_five_and_lower hd
  obtain ⟨hs, hIP⟩ := w35_q7841_core hP E hd
  apply w35_q7841_node_0 hP hP5 E hN5 h32 hs hIP
  intro p hp hlt
  have hge : 2 ≤ p := (hP p hp).1.two_le
  have hne : p ≠ 2 := (hP p hp).2
  omega

theorem not_dvd_7841 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 7841 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, hP5, E⟩ := setup h hS
  rw [he] at E
  have hp : 2 ^ (2 * 7841) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    tpd (mod_of_dvd_two_mod_four hd (by norm_num) h4)
  exact w35_k_q7841 hP hP5 E hp

end OMA.W35
