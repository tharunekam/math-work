import W34EnergyNormalize
import W34R4Sharp

open scoped BigOperators

namespace W34EnergyDifference

open W34Signed W34Difference W34R4Interval W34R4Difference
open W34Energy W34EnergyNormalize

/-- Differences whose translate by d remains a difference. -/
def retainedDifferences (A : Finset ℕ) (d : ℤ) : Finset ℤ :=
  (differenceSet A).filter (fun t : ℤ => t + d ∈ differenceSet A)

theorem card_retainedDifferences
    {A : Finset ℕ} (hB3 : IsB3 A) {d : ℤ}
    (hd : d ∈ differenceSet A) (hd0 : d ≠ 0) :
    (retainedDifferences A d).card = 2 * A.card - 2 := by
  rcases mem_differenceSet.mp hd with ⟨a, ha, b, hb, hval⟩
  have hab : a ≠ b := by
    intro heq
    apply hd0
    omega
  have hEq :
      retainedDifferences A d =
        differenceSet A ∩ translateSet (differenceSet A) ((b : ℤ) - (a : ℤ)) := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_filter.mp ht with ⟨htD, hshift⟩
      apply Finset.mem_inter.mpr
      refine ⟨htD, Finset.mem_image.mpr ⟨t + d, hshift, ?_⟩⟩
      omega
    · intro ht
      rcases Finset.mem_inter.mp ht with ⟨htD, htT⟩
      rcases Finset.mem_image.mp htT with ⟨y, hyD, hyt⟩
      apply Finset.mem_filter.mpr
      refine ⟨htD, ?_⟩
      have hy : y = t + d := by omega
      rw [← hy]
      exact hyD
  rw [hEq]
  exact card_difference_inter_translate hB3 hb ha (Ne.symm hab)

/-- The natural-number correction uses m^2+3-3*m, with one final subtraction. -/
theorem difference_energy_polynomial (m : ℕ) (hm : 2 ≤ m) :
    m * (4 * m - 4) + (2 * m ^ 2 - m) +
      (2 * m - 4) * (4 * m - 4) +
      (m ^ 2 + 3 - 3 * m) * (2 * m - 2) + 17 * m =
        2 * m ^ 3 + 6 * m ^ 2 + 10 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
  have h4 : 4 * (n + 2) - 4 = 4 * n + 4 := by omega
  have h0 : 2 * (n + 2) ^ 2 - (n + 2) = 2 * n ^ 2 + 7 * n + 6 := by
    have h : 2 * (n + 2) ^ 2 = (2 * n ^ 2 + 7 * n + 6) + (n + 2) := by ring
    omega
  have hgood : 2 * (n + 2) - 4 = 2 * n := by omega
  have hoff : (n + 2) ^ 2 + 3 - 3 * (n + 2) = n ^ 2 + n + 1 := by
    have h : (n + 2) ^ 2 + 3 = (n ^ 2 + n + 1) + 3 * (n + 2) := by ring
    omega
  have h2 : 2 * (n + 2) - 2 = 2 * n + 2 := by omega
  simp only [h4, h0, hgood, hoff, h2]
  ring

/-- A finite bound at a nonzero difference, with no claim of a leading coefficient one. -/
theorem energy6_nonzero_difference_bound
    {A : Finset ℕ} (hB3 : IsB3 A) {d : ℤ}
    (hd : d ∈ differenceSet A) (hd0 : d ≠ 0) (hm : 2 ≤ A.card) :
    energy6 A d + 17 * A.card ≤ 2 * A.card ^ 3 + 6 * A.card ^ 2 + 10 := by
  let D : Finset ℤ := differenceSet A
  let P : ℤ → Prop := fun t => t + d ∈ D
  let J : Finset ℤ := retainedDifferences A d
  let S : Finset ℤ := (D.erase 0).erase (-d)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hA
  have hzero : (0 : ℤ) ∈ D :=
    mem_differenceSet.mpr ⟨a, ha, a, ha, by omega⟩
  have hneg : -d ∈ D := by
    rcases mem_differenceSet.mp hd with ⟨u, hu, v, hv, huv⟩
    exact mem_differenceSet.mpr ⟨v, hv, u, hu, by omega⟩
  have hneg0 : -d ≠ 0 := by omega
  have hnegErase : -d ∈ D.erase 0 := Finset.mem_erase.mpr ⟨hneg0, hneg⟩
  have hzeroJ : (0 : ℤ) ∈ J := by
    apply Finset.mem_filter.mpr
    exact ⟨hzero, by simpa only [zero_add] using hd⟩
  have hnegJ : -d ∈ J := by
    apply Finset.mem_filter.mpr
    exact ⟨hneg, by simpa only [neg_add_cancel] using hzero⟩
  have hnegJErase : -d ∈ J.erase 0 := Finset.mem_erase.mpr ⟨hneg0, hnegJ⟩
  have hJcard : J.card = 2 * A.card - 2 :=
    card_retainedDifferences hB3 hd hd0
  have hJzeroCard := Finset.card_erase_add_one hzeroJ
  have hJnegCard := Finset.card_erase_add_one hnegJErase
  have hGoodEq : S.filter P = (J.erase 0).erase (-d) := by
    ext t
    simp only [S, J, retainedDifferences, P, D,
      Finset.mem_filter, Finset.mem_erase, and_assoc]
  have hGoodCard : (S.filter P).card = 2 * A.card - 4 := by
    rw [hGoodEq]
    omega
  have hDcard : D.card + A.card = A.card ^ 2 + 1 :=
    card_differenceSet_add_card hB3 ⟨a, ha⟩
  have hDzeroCard := Finset.card_erase_add_one hzero
  have hDnegCard : S.card + 1 = (D.erase 0).card :=
    Finset.card_erase_add_one hnegErase
  have hScard : S.card + 2 = D.card := by omega
  have hCardSplit := Finset.card_filter_add_card_filter_not (s := S) P
  have hBadCard :
      (S.filter (fun t : ℤ => ¬ P t)).card = A.card ^ 2 + 3 - 3 * A.card := by
    omega
  have hGoodSum :
      (∑ t ∈ S.filter P, r4 A (t + d)) =
        (2 * A.card - 4) * (4 * A.card - 4) := by
    calc
      _ = (S.filter P).card * (4 * A.card - 4) := by
        apply Finset.sum_const_nat
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htS, htD⟩
        have htn : t ≠ -d := (Finset.mem_erase.mp htS).1
        have htd0 : t + d ≠ 0 := by omega
        exact r4_of_mem_difference hB3 htD htd0
      _ = _ := by rw [hGoodCard]
  have hBadSum :
      (∑ t ∈ S.filter (fun t : ℤ => ¬ P t), r4 A (t + d)) ≤
        (A.card ^ 2 + 3 - 3 * A.card) * (2 * A.card - 2) := by
    calc
      _ ≤ ∑ _t ∈ S.filter (fun t : ℤ => ¬ P t), (2 * A.card - 2) := by
        apply Finset.sum_le_sum
        intro t ht
        exact W34R4Sharp.r4_le_twice_card_sub_two hB3 (Finset.mem_filter.mp ht).2
      _ = (S.filter (fun t : ℤ => ¬ P t)).card * (2 * A.card - 2) := by
        apply Finset.sum_const_nat
        intro t ht
        rfl
      _ = _ := by rw [hBadCard]
  have hSumSplit :=
    Finset.sum_filter_add_sum_filter_not S P (fun t : ℤ => r4 A (t + d))
  have hErase :
      (∑ t ∈ S, r4 A (t + d)) + r4 A 0 =
        ∑ t ∈ D.erase 0, r4 A (t + d) := by
    have h := Finset.sum_erase_add (D.erase 0) (fun t : ℤ => r4 A (t + d)) hnegErase
    simpa only [S, neg_add_cancel] using h
  rw [r4_zero hB3] at hErase
  have hRest :
      (∑ t ∈ D.erase 0, r4 A (t + d)) ≤
        (2 * A.card ^ 2 - A.card) +
          (2 * A.card - 4) * (4 * A.card - 4) +
          (A.card ^ 2 + 3 - 3 * A.card) * (2 * A.card - 2) := by
    calc
      _ = (∑ t ∈ S.filter P, r4 A (t + d)) +
          (∑ t ∈ S.filter (fun t : ℤ => ¬ P t), r4 A (t + d)) +
          (2 * A.card ^ 2 - A.card) := by
        rw [← hErase, ← hSumSplit]
      _ ≤ (2 * A.card - 4) * (4 * A.card - 4) +
          (A.card ^ 2 + 3 - 3 * A.card) * (2 * A.card - 2) +
          (2 * A.card ^ 2 - A.card) :=
        add_le_add_right (add_le_add hGoodSum.le hBadSum) _
      _ = _ := by omega
  have hEnergy :
      energy6 A d = A.card * r4 A d +
        ∑ t ∈ D.erase 0, r4 A (t + d) :=
    energy6_eq_erased_sum hB3 d
  rw [r4_of_mem_difference hB3 hd hd0] at hEnergy
  have hUpper :
      energy6 A d ≤
        A.card * (4 * A.card - 4) + (2 * A.card ^ 2 - A.card) +
          (2 * A.card - 4) * (4 * A.card - 4) +
          (A.card ^ 2 + 3 - 3 * A.card) * (2 * A.card - 2) := by
    omega
  have hPolynomial := difference_energy_polynomial A.card hm
  omega

end W34EnergyDifference
