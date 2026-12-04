import SevenHigh
import SevenReservedCore

/-!
Reserve one remaining successor factor of three when the known prefix has
no seed witness. The exact exponent-seven context either supplies a future
seed at least 2097153 or has one fewer available factor of three.
-/

open scoped BigOperators
open SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg B_anti)

namespace SevenReservedTail

theorem power_count_le_ledger (X : List ℕ) {k : ℕ}
    (hnot : ¬ 3 ^ 8 ∣ 3 ^ k * succProd X) :
    k ≤ ledgerLeft X := by
  unfold ledgerLeft ledgerLeftA
  by_contra hlt
  apply hnot
  split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
  · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)

theorem selected_threes_dvd {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    3 ^ B.card * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hp : 3 ^ B.card ∣ ∏ q ∈ B, (q + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hthree
  exact (Nat.mul_dvd_mul_right hp _).trans
    (prod_mul_dvd state.1 state.2.1 hBP hBX)

theorem three_card_le_ledger {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N) (hBP : B ⊆ P)
    (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  exact C.led (hd.trans (selected_threes_dvd state hBP hBX hthree))

theorem three_card_succ_le_ledger {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hnot : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)) :
    B.card + 1 ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  have hd' : 3 * 3 ^ 7 ∣ 3 * (3 ^ B.card * succProd X) := by
    simpa only [show (8 : ℕ) = 7 + 1 by rfl, pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hd
  have hcancel : 3 ^ 7 ∣ 3 ^ B.card * succProd X :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd'
  exact hnot (hcancel.trans (selected_threes_dvd state hBP hBX hthree))

private theorem residue_one_forces_large {r M : ℕ}
    (hr : 2 ≤ r) (hmod : r % M = 1) : M + 1 ≤ r := by
  have hlt : M < r := by
    by_contra hn
    have hle : r ≤ M := Nat.le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hsmall | heq
    · have hr1 : r = 1 := by simpa only [Nat.mod_eq_of_lt hsmall] using hmod
      exact (by decide : ¬ (2 : ℕ) ≤ 1) (hr1 ▸ hr)
    · have h01 : (0 : ℕ) = 1 := by simpa only [heq, Nat.mod_self] using hmod
      exact Nat.zero_ne_one h01
  exact Nat.succ_le_of_lt hlt

/-- A missing prefix seed reserves one capacity slot, or yields a distinguished large member. -/
theorem reserved_three_budget {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card + 1 ≤ ledgerLeft X ∨
      ∃ r ∈ B, r % 3 = 2 ∧ r % 2097152 = 1 ∧
        2097153 ≤ r ∧ B.card ≤ ledgerLeft X := by
  classical
  rcases C.root with ⟨r, hrP, hr3, hrmod⟩ | hnot
  · have hrX : r ∉ X := by
      intro hin
      have htrue : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
        List.any_eq_true.mpr ⟨r, hin, by rw [hr3, hrmod]; decide⟩
      rw [hnoSeed] at htrue
      cases htrue
    have hrdvd : 3 ∣ r + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hr3]
    by_cases hrB : r ∈ B
    · right
      have htwo := (C.hP r hrP).1.two_le
      exact ⟨r, hrB, hr3, hrmod, residue_one_forces_large htwo hrmod,
        three_card_le_ledger C state hBP hBX hthree⟩
    · left
      have hsub : insert r B ⊆ P := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrP
        · exact hBP hq
      have hdis : ∀ q ∈ insert r B, q ∉ X := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrX
        · exact hBX q hq
      have hdiv : ∀ q ∈ insert r B, 3 ∣ q + 1 := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrdvd
        · exact hthree q hq
      have hc := three_card_le_ledger C state hsub hdis hdiv
      simpa only [Finset.card_insert_of_notMem hrB] using hc
  · exact Or.inl (three_card_succ_le_ledger state hBP hBX hthree hnot)

theorem reserved_path_product {P B : Finset ℕ} {m w3 : ℕ}
    {X Y : List ℕ} {N : ℕ} (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hw3 : 2 ≤ w3) (hmin : ∀ q ∈ B, w3 ≤ q) :
    ∏ q ∈ B, pathWeight q ≤
      pathWeight w3 ^ (ledgerLeft X - 1) * pathWeight (max w3 2097153) := by
  refine prod_le_reserved_pow B pathWeight (pathWeight_one hw3)
    (pathWeight_one (hw3.trans (le_max_left _ _)))
    (fun q hq => B_nonneg (C.hP q (hBP hq)).1.pos)
    (fun q hq => B_anti hw3 (hmin q hq)) ?_
  rcases reserved_three_budget C state hnoSeed hBP hBX hthree with hc |
      ⟨r, hrB, _, _, hrlarge, hc⟩
  · exact Or.inl hc
  · refine Or.inr ⟨r, hrB, hc, ?_⟩
    exact B_anti (hw3.trans (le_max_left _ _)) (max_le (hmin r hrB) hrlarge)

end SevenReservedTail

#print axioms SevenReservedTail.reserved_path_product
