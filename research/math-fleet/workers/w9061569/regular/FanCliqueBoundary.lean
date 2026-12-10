import Mathlib

open scoped BigOperators
namespace Erdos552

/-- Charging distinct records into a product gives the finite wedge budget. -/
theorem fan_clique_charge_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset (α × β)) (A : Finset α) (B : Finset β)
    (h : T ⊆ A.product B) : T.card ≤ A.card * B.card := by
  calc
    T.card ≤ (A.product B).card := Finset.card_le_card h
    _ = A.card * B.card := Finset.card_product _ _

/-- A set of common leave centers cannot be covered by a smaller missing set. -/
theorem fan_clique_common_exclusion {α : Type*} [DecidableEq α]
    (C M : Finset α) (hsub : C ⊆ M) (hlarge : M.card < C.card) : False := by
  exact (not_lt_of_ge (Finset.card_le_card hsub)) hlarge

/-- If all class occupancies are at most one and the sum is full, all are one. -/
theorem fan_clique_occupancy {α : Type*} (S : Finset α) (f : α → ℕ)
    (hcap : ∀ i ∈ S, f i ≤ 1) (hsum : (∑ i ∈ S, f i) = S.card) :
    ∀ i ∈ S, f i = 1 := by
  classical
  intro i hi
  by_contra hn
  have hzero : f i = 0 := by have h := hcap i hi; omega
  have hle : (∑ j ∈ S.erase i, f j) ≤ (S.erase i).card := by
    calc
      (∑ j ∈ S.erase i, f j) ≤ ∑ j ∈ S.erase i, (1 : ℕ) :=
        Finset.sum_le_sum (fun j hj => hcap j (Finset.mem_of_mem_erase hj))
      _ = (S.erase i).card := by simp
  have hsplit : (∑ j ∈ S.erase i, f j) + f i = ∑ j ∈ S, f j :=
    Finset.sum_erase_add _ _ hi
  have hcard : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
  omega

/-- The cut of a closed neighborhood is bounded by its missing-edge budget. -/
theorem fan_clique_cut (n q C m degreeSum cut : ℤ)
    (hdegree : degreeSum ≤ n * (q + C))
    (hledger : cut = degreeSum - n * (n - 1) + 2 * m) :
    cut ≤ n * (q + C - n + 1) + 2 * m := by
  nlinarith only [hdegree, hledger]

/-- An integral class-size offset is locked by a bounded error below q. -/
theorem fan_clique_offset_lock (q c z K : ℤ) (hK : 0 ≤ K) (hq : K < q)
    (hlo : -K ≤ (c - z + 28) * q) (hhi : (c - z + 28) * q ≤ K) :
    c = z - 28 := by
  by_contra hn
  have hne : c - z + 28 ≠ 0 := by omega
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : c - z + 28 ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_right h' (show 0 ≤ q by omega)
    nlinarith only [hm, hlo, hq]
  · have h' : 1 ≤ c - z + 28 := by omega
    have hm := mul_le_mul_of_nonneg_right h' (show 0 ≤ q by omega)
    nlinarith only [hm, hhi, hq]

/-- A codegree-at-most-one hypothesis bounds the full two-step incidence sum. -/
theorem fan_clique_codegree_sum {α : Type*} (N S : Finset α) (a : α → α → ℕ)
    (h : ∀ z ∈ S, (∑ x ∈ N, a x z) ≤ 1) :
    (∑ x ∈ N, ∑ z ∈ S, a x z) ≤ S.card := by
  calc
    (∑ x ∈ N, ∑ z ∈ S, a x z) = ∑ z ∈ S, ∑ x ∈ N, a x z := Finset.sum_comm
    _ ≤ ∑ z ∈ S, (1 : ℕ) := Finset.sum_le_sum h
    _ = S.card := by simp

/-- Exact finite second-order contradiction at the last optimized equality histogram.
The four neighbor classes have respective sizes q-14, 4, 2, 8; the target
has 16(q-3) vertices and the respective incidence row counts are 16, 8, 14, 18. -/
theorem fan_clique_t28_contradiction {α : Type*} (J T B V S : Finset α)
    (a : α → α → ℕ) (q : ℕ) (hq : 14 ≤ q)
    (hJcard : J.card = q - 14) (hTcard : T.card = 4)
    (hBcard : B.card = 2) (hVcard : V.card = 8)
    (hScard : S.card = 16 * (q - 3))
    (hJrow : ∀ x ∈ J, (∑ z ∈ S, a x z) = 16)
    (hTrow : ∀ x ∈ T, (∑ z ∈ S, a x z) = 8)
    (hBrow : ∀ x ∈ B, (∑ z ∈ S, a x z) = 14)
    (hVrow : ∀ x ∈ V, (∑ z ∈ S, a x z) = 18)
    (hcodegree : ∀ z ∈ S, (∑ x ∈ J, a x z) + (∑ x ∈ T, a x z) +
      (∑ x ∈ B, a x z) + (∑ x ∈ V, a x z) ≤ 1) : False := by
  have hbound : (∑ z ∈ S, ((∑ x ∈ J, a x z) + (∑ x ∈ T, a x z) +
      (∑ x ∈ B, a x z) + (∑ x ∈ V, a x z))) ≤ S.card := by
    calc
      _ ≤ ∑ z ∈ S, (1 : ℕ) := Finset.sum_le_sum hcodegree
      _ = S.card := by simp
  have hjc : (∑ x ∈ J, ∑ z ∈ S, a x z) = ∑ z ∈ S, ∑ x ∈ J, a x z := Finset.sum_comm
  have htc : (∑ x ∈ T, ∑ z ∈ S, a x z) = ∑ z ∈ S, ∑ x ∈ T, a x z := Finset.sum_comm
  have hbc : (∑ x ∈ B, ∑ z ∈ S, a x z) = ∑ z ∈ S, ∑ x ∈ B, a x z := Finset.sum_comm
  have hvc : (∑ x ∈ V, ∑ z ∈ S, a x z) = ∑ z ∈ S, ∑ x ∈ V, a x z := Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hbound
  rw [← hjc, ← htc, ← hbc, ← hvc] at hbound
  have hj : (∑ x ∈ J, ∑ z ∈ S, a x z) = J.card * 16 := by
    calc
      _ = ∑ x ∈ J, (16 : ℕ) := Finset.sum_congr rfl hJrow
      _ = J.card * 16 := by simp [nsmul_eq_mul]
  have ht : (∑ x ∈ T, ∑ z ∈ S, a x z) = T.card * 8 := by
    calc
      _ = ∑ x ∈ T, (8 : ℕ) := Finset.sum_congr rfl hTrow
      _ = T.card * 8 := by simp [nsmul_eq_mul]
  have hb : (∑ x ∈ B, ∑ z ∈ S, a x z) = B.card * 14 := by
    calc
      _ = ∑ x ∈ B, (14 : ℕ) := Finset.sum_congr rfl hBrow
      _ = B.card * 14 := by simp [nsmul_eq_mul]
  have hv : (∑ x ∈ V, ∑ z ∈ S, a x z) = V.card * 18 := by
    calc
      _ = ∑ x ∈ V, (18 : ℕ) := Finset.sum_congr rfl hVrow
      _ = V.card * 18 := by simp [nsmul_eq_mul]
  rw [hj, ht, hb, hv, hJcard, hTcard, hBcard, hVcard, hScard] at hbound
  omega

end Erdos552

#print axioms Erdos552.fan_clique_charge_card
#print axioms Erdos552.fan_clique_common_exclusion
#print axioms Erdos552.fan_clique_occupancy
#print axioms Erdos552.fan_clique_cut
#print axioms Erdos552.fan_clique_offset_lock
#print axioms Erdos552.fan_clique_codegree_sum
#print axioms Erdos552.fan_clique_t28_contradiction
