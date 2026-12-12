import SunCoreAxesA62e
import SunCoreMixedCRTA62e
import SunCoreLiftA62e
import SunCoreDataBridgeA62e
import lemmas.SunCoreCapacityA639

/-!
# Actual surviving seeds for the original 48-row Sun core

For every prime-indexed assignment of forbidden residues, the construction
below produces at least 735 distinct natural residues below 2027025 avoiding
every original core row. It first realizes the five actual pure-axis survivor
sets by CRT, then removes all mixed constraints using their normalized
capacities. No independence of forbidden residues or exact-minimum axis sizes
is assumed.

Original finite sieve mathematics: sess-20261208-1450-91c7b2.
Actual axis, CRT, fiber and gcd interfaces: sess-20261210-0100-a62e.
Abstract counting, original certificate and this assembly:
sess-20261210-0037-a639.

The prime/order interpretation, reverse-peeling construction, large-prime
control and registered conjecture remain separate obligations.
-/

namespace SunCoreSurvivorsA639

open SunCoreAxesA62e SunCoreCRTA62e SunCoreLiftA62e
open SunPeelingCertificateA639

private def mixedRows : List Row :=
  coreRows.filter (fun row => !(isPure row))

private def badCore (forbidden : ℕ → ℕ) (row : Row) (b : Fin 2027025) : Bool :=
  decide (b.val % row.2 = forbidden row.1 % row.2)

/-- The actual bounded CRT representatives of all pure-axis choices. -/
noncomputable def coreDomain (forbidden : ℕ → ℕ) : Finset (Fin 2027025) :=
  survivingRepresentatives
    (liftToFin 81 (coreAxis81 forbidden))
    (liftToFin 25 (coreAxis25 forbidden))
    (liftToFin 7 (coreAxis7 forbidden))
    (liftToFin 11 (coreAxis11 forbidden))
    (liftToFin 13 (coreAxis13 forbidden))

private noncomputable def safeCore (forbidden : ℕ → ℕ) : List (Fin 2027025) :=
  SunDigitPeelingA639.surviving (coreDomain forbidden).toList mixedRows
    (badCore forbidden)

/-- Concrete, distinct natural seed candidates after both pure and mixed exclusions. -/
noncomputable def coreSeeds (forbidden : ℕ → ℕ) : List ℕ :=
  (safeCore forbidden).map Fin.val

private theorem axis_fiber_bound (Q : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range Q) (hQ : 0 < Q) (m r : ℕ) :
    ((liftToFin Q S).filter
      (fun a => a.val % Nat.gcd m Q = r % Nat.gcd m Q)).card ≤
        Q / Nat.gcd m Q := by
  rw [card_filter_liftToFin Q S hS
    (fun z : ℕ => z % Nat.gcd m Q = r % Nat.gcd m Q)]
  exact residueFiber_card_le_of_subset Q (Nat.gcd m Q) r S hS
    (Nat.gcd_pos_of_pos_right m hQ) (Nat.gcd_dvd_right m Q)

private theorem core_domain_lower (forbidden : ℕ → ℕ) :
    494208 ≤ (coreDomain forbidden).card := by
  have sub81 := axisSurvivors_subset_range 81 axis81Rows forbidden
  have sub25 := axisSurvivors_subset_range 25 axis25Rows forbidden
  have sub7 := axisSurvivors_subset_range 7 axis7Rows forbidden
  have sub11 := axisSurvivors_subset_range 11 axis11Rows forbidden
  have sub13 := axisSurvivors_subset_range 13 axis13Rows forbidden
  unfold coreDomain
  rw [card_survivingRepresentatives,
    card_liftToFin 81 (coreAxis81 forbidden) sub81,
    card_liftToFin 25 (coreAxis25 forbidden) sub25,
    card_liftToFin 7 (coreAxis7 forbidden) sub7,
    card_liftToFin 11 (coreAxis11 forbidden) sub11,
    card_liftToFin 13 (coreAxis13 forbidden) sub13]
  have h13 : 13 ≤ (coreAxis13 forbidden).card :=
    (coreAxis13_card forbidden).symm.le
  calc
    494208 = 44 * 18 * 6 * 8 * 13 := by decide
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul (coreAxis81_card_lower forbidden)
            (coreAxis25_card_lower forbidden))
          (coreAxis7_card_lower forbidden))
        (coreAxis11_card_lower forbidden)) h13

private theorem core_modulus_divides (row : Row) (hr : row ∈ coreRows) :
    row.2 ∣ 2027025 := by
  have checked := List.all_eq_true.mp core_moduli_divide row hr
  exact Nat.dvd_of_mod_eq_zero (eq_of_beq (Bool.and_eq_true_iff.mp checked).2)

/-- A row's original weight bounds its fraction of the actual CRT domain. -/
private theorem mixed_capacity (forbidden : ℕ → ℕ) (row : Row)
    (hr : row ∈ mixedRows) :
    494208 * (coreDomain forbidden).toList.countP (badCore forbidden row) ≤
      SunCoreDataBridgeA62e.gcdWeight row * (coreDomain forbidden).toList.length := by
  classical
  have hcore : row ∈ coreRows := (List.mem_filter.mp hr).1
  have hm := core_modulus_divides row hcore
  have sub81 := axisSurvivors_subset_range 81 axis81Rows forbidden
  have sub25 := axisSurvivors_subset_range 25 axis25Rows forbidden
  have sub7 := axisSurvivors_subset_range 7 axis7Rows forbidden
  have sub11 := axisSurvivors_subset_range 11 axis11Rows forbidden
  have sub13 := axisSurvivors_subset_range 13 axis13Rows forbidden
  let S81 := liftToFin 81 (coreAxis81 forbidden)
  let S25 := liftToFin 25 (coreAxis25 forbidden)
  let S7 := liftToFin 7 (coreAxis7 forbidden)
  let S11 := liftToFin 11 (coreAxis11 forbidden)
  let S13 := liftToFin 13 (coreAxis13 forbidden)
  let B81 := (S81.filter
    (fun a => a.val % Nat.gcd row.2 81 = forbidden row.1 % Nat.gcd row.2 81)).card
  let B25 := (S25.filter
    (fun a => a.val % Nat.gcd row.2 25 = forbidden row.1 % Nat.gcd row.2 25)).card
  let B7 := (S7.filter
    (fun a => a.val % Nat.gcd row.2 7 = forbidden row.1 % Nat.gcd row.2 7)).card
  let B11 := (S11.filter
    (fun a => a.val % Nat.gcd row.2 11 = forbidden row.1 % Nat.gcd row.2 11)).card
  let B13 := (S13.filter
    (fun a => a.val % Nat.gcd row.2 13 = forbidden row.1 % Nat.gcd row.2 13)).card
  have lower81 : 44 ≤ S81.card := by
    dsimp only [S81]
    rw [card_liftToFin 81 (coreAxis81 forbidden) sub81]
    exact coreAxis81_card_lower forbidden
  have lower25 : 18 ≤ S25.card := by
    dsimp only [S25]
    rw [card_liftToFin 25 (coreAxis25 forbidden) sub25]
    exact coreAxis25_card_lower forbidden
  have lower7 : 6 ≤ S7.card := by
    dsimp only [S7]
    rw [card_liftToFin 7 (coreAxis7 forbidden) sub7]
    exact coreAxis7_card_lower forbidden
  have lower11 : 8 ≤ S11.card := by
    dsimp only [S11]
    rw [card_liftToFin 11 (coreAxis11 forbidden) sub11]
    exact coreAxis11_card_lower forbidden
  have lower13 : 13 ≤ S13.card := by
    dsimp only [S13]
    rw [card_liftToFin 13 (coreAxis13 forbidden) sub13, coreAxis13_card]
  have bound81 : B81 ≤ S81.card := Finset.card_le_card (Finset.filter_subset _ _)
  have bound25 : B25 ≤ S25.card := Finset.card_le_card (Finset.filter_subset _ _)
  have bound7 : B7 ≤ S7.card := Finset.card_le_card (Finset.filter_subset _ _)
  have bound11 : B11 ≤ S11.card := Finset.card_le_card (Finset.filter_subset _ _)
  have bound13 : B13 ≤ S13.card := Finset.card_le_card (Finset.filter_subset _ _)
  have cap81 : B81 ≤ 81 / Nat.gcd row.2 81 :=
    axis_fiber_bound 81 (coreAxis81 forbidden) sub81 (by decide) row.2 (forbidden row.1)
  have cap25 : B25 ≤ 25 / Nat.gcd row.2 25 :=
    axis_fiber_bound 25 (coreAxis25 forbidden) sub25 (by decide) row.2 (forbidden row.1)
  have cap7 : B7 ≤ 7 / Nat.gcd row.2 7 :=
    axis_fiber_bound 7 (coreAxis7 forbidden) sub7 (by decide) row.2 (forbidden row.1)
  have cap11 : B11 ≤ 11 / Nat.gcd row.2 11 :=
    axis_fiber_bound 11 (coreAxis11 forbidden) sub11 (by decide) row.2 (forbidden row.1)
  have cap13 : B13 ≤ 13 / Nat.gcd row.2 13 :=
    axis_fiber_bound 13 (coreAxis13 forbidden) sub13 (by decide) row.2 (forbidden row.1)
  have r81 := SunCoreCapacityA639.coordinate_ratio 44 S81.card B81
    (81 / Nat.gcd row.2 81) lower81 bound81 cap81
  have r25 := SunCoreCapacityA639.coordinate_ratio 18 S25.card B25
    (25 / Nat.gcd row.2 25) lower25 bound25 cap25
  have r7 := SunCoreCapacityA639.coordinate_ratio 6 S7.card B7
    (7 / Nat.gcd row.2 7) lower7 bound7 cap7
  have r11 := SunCoreCapacityA639.coordinate_ratio 8 S11.card B11
    (11 / Nat.gcd row.2 11) lower11 bound11 cap11
  have r13 := SunCoreCapacityA639.coordinate_ratio 13 S13.card B13
    (13 / Nat.gcd row.2 13) lower13 bound13 cap13
  have product_bound := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r81 r25) r7) r11) r13
  change 494208 * (coreDomain forbidden).toList.countP
    (fun b => decide (b.val % row.2 = forbidden row.1 % row.2)) ≤ _
  rw [countP_toList_eq_card_filter, Finset.length_toList]
  change 494208 *
      ((survivingRepresentatives S81 S25 S7 S11 S13).filter
        (fun b => b.val % row.2 = forbidden row.1 % row.2)).card ≤
    SunCoreDataBridgeA62e.gcdWeight row *
      (survivingRepresentatives S81 S25 S7 S11 S13).card
  rw [card_filter_survivingRepresentatives_mod_eq S81 S25 S7 S11 S13 hm,
    card_survivingRepresentatives]
  change 494208 * (B81 * B25 * B7 * B11 * B13) ≤
    SunCoreDataBridgeA62e.gcdWeight row *
      (S81.card * S25.card * S7.card * S11.card * S13.card)
  convert product_bound using 1
  · ring
  · unfold SunCoreDataBridgeA62e.gcdWeight
    ring

private theorem pure_safe (forbidden : ℕ → ℕ) (b : Fin 2027025)
    (hb : b ∈ coreDomain forbidden) (row : Row) (hr : row ∈ coreRows)
    (hp : isPure row = true) :
    b.val % row.2 ≠ forbidden row.1 % row.2 := by
  have coords := (mem_survivingRepresentatives
    (liftToFin 81 (coreAxis81 forbidden))
    (liftToFin 25 (coreAxis25 forbidden))
    (liftToFin 7 (coreAxis7 forbidden))
    (liftToFin 11 (coreAxis11 forbidden))
    (liftToFin 13 (coreAxis13 forbidden)) b).mp hb
  have h81 := (mem_coreAxis81 forbidden (b.val % 81)).mp
    ((mem_liftToFin 81 (coreAxis81 forbidden) (residues b).1).mp coords.1)
  have h25 := (mem_coreAxis25 forbidden (b.val % 25)).mp
    ((mem_liftToFin 25 (coreAxis25 forbidden) (residues b).2.1).mp coords.2.1)
  have h7 := (mem_coreAxis7 forbidden (b.val % 7)).mp
    ((mem_liftToFin 7 (coreAxis7 forbidden) (residues b).2.2.1).mp coords.2.2.1)
  have h11 := (mem_coreAxis11 forbidden (b.val % 11)).mp
    ((mem_liftToFin 11 (coreAxis11 forbidden) (residues b).2.2.2.1).mp coords.2.2.2.1)
  have member : row ∈ coreRows.filter isPure := List.mem_filter.mpr ⟨hr, hp⟩
  rw [SunCoreDataBridgeA62e.pure_coreRows] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Nat.mod_mod_of_dvd b.val (by decide : 3 ∣ 81)] using h81.2.1
  · simpa only [Nat.mod_mod_of_dvd b.val (by decide : 5 ∣ 25)] using h25.2.1
  · simpa only [Nat.mod_mod_of_dvd b.val (by decide : 9 ∣ 81)] using h81.2.2.1
  · simpa only [Nat.mod_mod] using h11.2.1
  · simpa only [Nat.mod_mod] using h11.2.2.1
  · simpa only [Nat.mod_mod] using h25.2.2.1
  · simpa only [Nat.mod_mod] using h81.2.2.2
  · simpa only [Nat.mod_mod] using h7.2
  · simpa only [Nat.mod_mod] using h11.2.2.2
  · simpa only [Nat.mod_mod] using h25.2.2.2

/-- The actual core seed construction never repeats a natural residue. -/
theorem coreSeeds_nodup (forbidden : ℕ → ℕ) : (coreSeeds forbidden).Nodup := by
  unfold coreSeeds
  apply List.Pairwise.map (fun b : Fin 2027025 => b.val)
    (fun x y (different : x ≠ y) same => different (Fin.ext same))
  exact SunDigitPeelingA639.surviving_nodup (coreDomain forbidden).toList mixedRows
    (badCore forbidden) (coreDomain forbidden).nodup_toList

/-- At least 735 genuine core residues survive every arbitrary forbidden assignment. -/
theorem coreSeeds_length_lower (forbidden : ℕ → ℕ) :
    735 ≤ (coreSeeds forbidden).length := by
  have size_lower : 494208 ≤ (coreDomain forbidden).toList.length := by
    simpa only [Finset.length_toList] using core_domain_lower forbidden
  have sum_weight : (mixedRows.map SunCoreDataBridgeA62e.gcdWeight).sum = 493473 :=
    SunCoreDataBridgeA62e.gcd_mixed_budget
  have budget : (mixedRows.map SunCoreDataBridgeA62e.gcdWeight).sum ≤ 494208 := by
    rw [sum_weight]
    decide
  have count : 494208 - (mixedRows.map SunCoreDataBridgeA62e.gcdWeight).sum ≤
      (safeCore forbidden).length :=
    SunCoreCapacityA639.normalized_survivor_count (coreDomain forbidden).toList mixedRows
      (badCore forbidden) SunCoreDataBridgeA62e.gcdWeight 494208
      (by decide) size_lower (mixed_capacity forbidden) budget
  rw [sum_weight] at count
  simpa only [coreSeeds, List.length_map] using count

/-- Every produced seed is bounded and avoids every original pure or mixed row. -/
theorem coreSeeds_safe (forbidden : ℕ → ℕ) (b : ℕ)
    (hb : b ∈ coreSeeds forbidden) :
    b < 2027025 ∧
      ∀ row ∈ coreRows, b % row.2 ≠ forbidden row.1 % row.2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  have surviving := (SunDigitPeelingA639.mem_surviving
    (coreDomain forbidden).toList mixedRows (badCore forbidden) x).mp hx
  have domain : x ∈ coreDomain forbidden := by
    simpa only [Finset.mem_toList] using surviving.1
  refine ⟨x.isLt, ?_⟩
  intro row hr
  cases hp : isPure row with
  | false =>
    have hrow : row ∈ mixedRows := List.mem_filter.mpr ⟨hr, by simp only [hp, Bool.not_false]⟩
    have avoided := surviving.2 row hrow
    exact of_decide_eq_false avoided
  | true =>
    exact pure_safe forbidden x domain row hr hp

end SunCoreSurvivorsA639
