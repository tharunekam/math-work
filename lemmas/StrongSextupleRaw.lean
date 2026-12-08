import StrongSextupleLocal

set_option Elab.async false

namespace SquareAdditiveSearch.StrongSextupleLocal

/-- Each entry records the numerator, denominator, and residue of one published
sextuple element. Denominators are invertible modulo 53. -/
def sextupleData : List (Nat × Nat × Nat) :=
  [(30464, 2223, 39),
   (22815, 5168, 50),
   (361, 7956, 16),
   (85524782446417734784, 49119640878715960913, 52),
   (1109399105264038520087475, 565847599498889841441728368, 37),
   (1041549956821050484783754075, 22270355431796012122144368, 0)]

theorem sextupleResidues :
    sextupleData.map (fun row => row.2.2) = [39, 50, 16, 52, 37, 0] ∧
    sextupleData.all (fun row =>
      row.2.1 % 53 != 0 && row.1 % 53 == (row.2.2 * row.2.1) % 53) = true := by
  decide

private def clear (partition : Fin 6) (m n : Nat) : Bool :=
  !admissible partition m n || (m == 0 && n == 0)

/-- Three first coordinates per block, with two in the last block. -/
private def block (partition : Fin 6) (b : Fin 18) : Bool :=
  (List.range (if b.val < 17 then 3 else 2)).all fun i =>
    (List.range 53).all fun n => clear partition (3 * b.val + i) n

private theorem cert0_0 : block 0 0 = true := by decide +kernel
private theorem cert0_1 : block 0 1 = true := by decide +kernel
private theorem cert0_2 : block 0 2 = true := by decide +kernel
private theorem cert0_3 : block 0 3 = true := by decide +kernel
private theorem cert0_4 : block 0 4 = true := by decide +kernel
private theorem cert0_5 : block 0 5 = true := by decide +kernel
private theorem cert0_6 : block 0 6 = true := by decide +kernel
private theorem cert0_7 : block 0 7 = true := by decide +kernel
private theorem cert0_8 : block 0 8 = true := by decide +kernel
private theorem cert0_9 : block 0 9 = true := by decide +kernel
private theorem cert0_10 : block 0 10 = true := by decide +kernel
private theorem cert0_11 : block 0 11 = true := by decide +kernel
private theorem cert0_12 : block 0 12 = true := by decide +kernel
private theorem cert0_13 : block 0 13 = true := by decide +kernel
private theorem cert0_14 : block 0 14 = true := by decide +kernel
private theorem cert0_15 : block 0 15 = true := by decide +kernel
private theorem cert0_16 : block 0 16 = true := by decide +kernel
private theorem cert0_17 : block 0 17 = true := by decide +kernel
private theorem cert1_0 : block 1 0 = true := by decide +kernel
private theorem cert1_1 : block 1 1 = true := by decide +kernel
private theorem cert1_2 : block 1 2 = true := by decide +kernel
private theorem cert1_3 : block 1 3 = true := by decide +kernel
private theorem cert1_4 : block 1 4 = true := by decide +kernel
private theorem cert1_5 : block 1 5 = true := by decide +kernel
private theorem cert1_6 : block 1 6 = true := by decide +kernel
private theorem cert1_7 : block 1 7 = true := by decide +kernel
private theorem cert1_8 : block 1 8 = true := by decide +kernel
private theorem cert1_9 : block 1 9 = true := by decide +kernel
private theorem cert1_10 : block 1 10 = true := by decide +kernel
private theorem cert1_11 : block 1 11 = true := by decide +kernel
private theorem cert1_12 : block 1 12 = true := by decide +kernel
private theorem cert1_13 : block 1 13 = true := by decide +kernel
private theorem cert1_14 : block 1 14 = true := by decide +kernel
private theorem cert1_15 : block 1 15 = true := by decide +kernel
private theorem cert1_16 : block 1 16 = true := by decide +kernel
private theorem cert1_17 : block 1 17 = true := by decide +kernel
private theorem cert2_0 : block 2 0 = true := by decide +kernel
private theorem cert2_1 : block 2 1 = true := by decide +kernel
private theorem cert2_2 : block 2 2 = true := by decide +kernel
private theorem cert2_3 : block 2 3 = true := by decide +kernel
private theorem cert2_4 : block 2 4 = true := by decide +kernel
private theorem cert2_5 : block 2 5 = true := by decide +kernel
private theorem cert2_6 : block 2 6 = true := by decide +kernel
private theorem cert2_7 : block 2 7 = true := by decide +kernel
private theorem cert2_8 : block 2 8 = true := by decide +kernel
private theorem cert2_9 : block 2 9 = true := by decide +kernel
private theorem cert2_10 : block 2 10 = true := by decide +kernel
private theorem cert2_11 : block 2 11 = true := by decide +kernel
private theorem cert2_12 : block 2 12 = true := by decide +kernel
private theorem cert2_13 : block 2 13 = true := by decide +kernel
private theorem cert2_14 : block 2 14 = true := by decide +kernel
private theorem cert2_15 : block 2 15 = true := by decide +kernel
private theorem cert2_16 : block 2 16 = true := by decide +kernel
private theorem cert2_17 : block 2 17 = true := by decide +kernel
private theorem cert3_0 : block 3 0 = true := by decide +kernel
private theorem cert3_1 : block 3 1 = true := by decide +kernel
private theorem cert3_2 : block 3 2 = true := by decide +kernel
private theorem cert3_3 : block 3 3 = true := by decide +kernel
private theorem cert3_4 : block 3 4 = true := by decide +kernel
private theorem cert3_5 : block 3 5 = true := by decide +kernel
private theorem cert3_6 : block 3 6 = true := by decide +kernel
private theorem cert3_7 : block 3 7 = true := by decide +kernel
private theorem cert3_8 : block 3 8 = true := by decide +kernel
private theorem cert3_9 : block 3 9 = true := by decide +kernel
private theorem cert3_10 : block 3 10 = true := by decide +kernel
private theorem cert3_11 : block 3 11 = true := by decide +kernel
private theorem cert3_12 : block 3 12 = true := by decide +kernel
private theorem cert3_13 : block 3 13 = true := by decide +kernel
private theorem cert3_14 : block 3 14 = true := by decide +kernel
private theorem cert3_15 : block 3 15 = true := by decide +kernel
private theorem cert3_16 : block 3 16 = true := by decide +kernel
private theorem cert3_17 : block 3 17 = true := by decide +kernel
private theorem cert4_0 : block 4 0 = true := by decide +kernel
private theorem cert4_1 : block 4 1 = true := by decide +kernel
private theorem cert4_2 : block 4 2 = true := by decide +kernel
private theorem cert4_3 : block 4 3 = true := by decide +kernel
private theorem cert4_4 : block 4 4 = true := by decide +kernel
private theorem cert4_5 : block 4 5 = true := by decide +kernel
private theorem cert4_6 : block 4 6 = true := by decide +kernel
private theorem cert4_7 : block 4 7 = true := by decide +kernel
private theorem cert4_8 : block 4 8 = true := by decide +kernel
private theorem cert4_9 : block 4 9 = true := by decide +kernel
private theorem cert4_10 : block 4 10 = true := by decide +kernel
private theorem cert4_11 : block 4 11 = true := by decide +kernel
private theorem cert4_12 : block 4 12 = true := by decide +kernel
private theorem cert4_13 : block 4 13 = true := by decide +kernel
private theorem cert4_14 : block 4 14 = true := by decide +kernel
private theorem cert4_15 : block 4 15 = true := by decide +kernel
private theorem cert4_16 : block 4 16 = true := by decide +kernel
private theorem cert4_17 : block 4 17 = true := by decide +kernel
private theorem cert5_0 : block 5 0 = true := by decide +kernel
private theorem cert5_1 : block 5 1 = true := by decide +kernel
private theorem cert5_2 : block 5 2 = true := by decide +kernel
private theorem cert5_3 : block 5 3 = true := by decide +kernel
private theorem cert5_4 : block 5 4 = true := by decide +kernel
private theorem cert5_5 : block 5 5 = true := by decide +kernel
private theorem cert5_6 : block 5 6 = true := by decide +kernel
private theorem cert5_7 : block 5 7 = true := by decide +kernel
private theorem cert5_8 : block 5 8 = true := by decide +kernel
private theorem cert5_9 : block 5 9 = true := by decide +kernel
private theorem cert5_10 : block 5 10 = true := by decide +kernel
private theorem cert5_11 : block 5 11 = true := by decide +kernel
private theorem cert5_12 : block 5 12 = true := by decide +kernel
private theorem cert5_13 : block 5 13 = true := by decide +kernel
private theorem cert5_14 : block 5 14 = true := by decide +kernel
private theorem cert5_15 : block 5 15 = true := by decide +kernel
private theorem cert5_16 : block 5 16 = true := by decide +kernel
private theorem cert5_17 : block 5 17 = true := by decide +kernel

private theorem coverage (p : Fin 6) (b : Fin 18) : block p b = true := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert0_0
  · exact cert0_1
  · exact cert0_2
  · exact cert0_3
  · exact cert0_4
  · exact cert0_5
  · exact cert0_6
  · exact cert0_7
  · exact cert0_8
  · exact cert0_9
  · exact cert0_10
  · exact cert0_11
  · exact cert0_12
  · exact cert0_13
  · exact cert0_14
  · exact cert0_15
  · exact cert0_16
  · exact cert0_17
  · exact cert1_0
  · exact cert1_1
  · exact cert1_2
  · exact cert1_3
  · exact cert1_4
  · exact cert1_5
  · exact cert1_6
  · exact cert1_7
  · exact cert1_8
  · exact cert1_9
  · exact cert1_10
  · exact cert1_11
  · exact cert1_12
  · exact cert1_13
  · exact cert1_14
  · exact cert1_15
  · exact cert1_16
  · exact cert1_17
  · exact cert2_0
  · exact cert2_1
  · exact cert2_2
  · exact cert2_3
  · exact cert2_4
  · exact cert2_5
  · exact cert2_6
  · exact cert2_7
  · exact cert2_8
  · exact cert2_9
  · exact cert2_10
  · exact cert2_11
  · exact cert2_12
  · exact cert2_13
  · exact cert2_14
  · exact cert2_15
  · exact cert2_16
  · exact cert2_17
  · exact cert3_0
  · exact cert3_1
  · exact cert3_2
  · exact cert3_3
  · exact cert3_4
  · exact cert3_5
  · exact cert3_6
  · exact cert3_7
  · exact cert3_8
  · exact cert3_9
  · exact cert3_10
  · exact cert3_11
  · exact cert3_12
  · exact cert3_13
  · exact cert3_14
  · exact cert3_15
  · exact cert3_16
  · exact cert3_17
  · exact cert4_0
  · exact cert4_1
  · exact cert4_2
  · exact cert4_3
  · exact cert4_4
  · exact cert4_5
  · exact cert4_6
  · exact cert4_7
  · exact cert4_8
  · exact cert4_9
  · exact cert4_10
  · exact cert4_11
  · exact cert4_12
  · exact cert4_13
  · exact cert4_14
  · exact cert4_15
  · exact cert4_16
  · exact cert4_17
  · exact cert5_0
  · exact cert5_1
  · exact cert5_2
  · exact cert5_3
  · exact cert5_4
  · exact cert5_5
  · exact cert5_6
  · exact cert5_7
  · exact cert5_8
  · exact cert5_9
  · exact cert5_10
  · exact cert5_11
  · exact cert5_12
  · exact cert5_13
  · exact cert5_14
  · exact cert5_15
  · exact cert5_16
  · exact cert5_17

/-- The vanishing pair is the only admissible raw residue pair. -/
theorem rawPoleIsZero (partition : Fin 6) (m n : Fin 53) :
    admissible partition m.val n.val = true → m.val = 0 ∧ n.val = 0 := by
  intro h
  let b : Fin 18 := ⟨m.val / 3, by omega⟩
  let i := m.val % 3
  have bi : i < (if b.val < 17 then 3 else 2) := by
    dsimp [i, b]
    split <;> omega
  have row := List.all_eq_true.mp (coverage partition b) i (List.mem_range.mpr bi)
  have cell := List.all_eq_true.mp row n.val (List.mem_range.mpr n.isLt)
  have hm : 3 * b.val + i = m.val := by dsimp [b, i]; omega
  change clear partition (3 * b.val + i) n.val = true at cell
  simpa [clear, hm, h] using cell

/-- Arbitrary natural coordinates can be reduced independently. No choice of
a projective representative or modular inverse is required. -/
theorem noRawPole (partition : Fin 6) (m n : Nat)
    (nonzero : m % 53 ≠ 0 ∨ n % 53 ≠ 0) :
    admissible partition (m % 53) (n % 53) = false := by
  cases h : admissible partition (m % 53) (n % 53) with
  | false => rfl
  | true =>
    obtain ⟨hm, hn⟩ := rawPoleIsZero partition
      ⟨m % 53, Nat.mod_lt _ (by decide)⟩ ⟨n % 53, Nat.mod_lt _ (by decide)⟩ h
    exact False.elim (nonzero.elim (fun h => h hm) (fun h => h hn))

end SquareAdditiveSearch.StrongSextupleLocal
