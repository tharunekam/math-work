import SparseCover

namespace Erdos203Work.CommonShear

abbrev A : ℕ := 92660628618437115300356803937051328520427610
abbrev m : ℕ := 67415490120233006215672331526234686277489379

/-- A horizontal class, its period, and its proper divisor. -/
private def rows : Fin 24 → SparseCover.Row :=
  ![⟨2, 3, 7⟩,
    ⟨0, 4, 5⟩,
    ⟨0, 5, 31⟩,
    ⟨6, 7, 127⟩,
    ⟨1, 8, 17⟩,
    ⟨4, 9, 73⟩,
    ⟨1, 10, 11⟩,
    ⟨6, 12, 13⟩,
    ⟨7, 14, 43⟩,
    ⟨16, 18, 19⟩,
    ⟨19, 20, 41⟩,
    ⟨1, 21, 337⟩,
    ⟨21, 24, 241⟩,
    ⟨3, 28, 29⟩,
    ⟨23, 28, 113⟩,
    ⟨32, 35, 71⟩,
    ⟨10, 36, 37⟩,
    ⟨28, 45, 631⟩,
    ⟨37, 48, 97⟩,
    ⟨13, 48, 673⟩,
    ⟨3, 60, 61⟩,
    ⟨47, 70, 281⟩,
    ⟨43, 180, 181⟩,
    ⟨57, 210, 211⟩]

private theorem horizontal : SparseCover.Covers rows 1 0 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · apply SparseCover.split rows 2 (by decide)
    intro j
    fin_cases j
    · exact SparseCover.leaf rows 1 (by decide) (by decide)
    · apply SparseCover.split rows 3 (by decide)
      intro j
      fin_cases j
      · exact SparseCover.leaf rows 0 (by decide) (by decide)
      · exact SparseCover.leaf rows 7 (by decide) (by decide)
      · apply SparseCover.split rows 3 (by decide)
        intro j
        fin_cases j
        · exact SparseCover.leaf rows 16 (by decide) (by decide)
        · exact SparseCover.leaf rows 5 (by decide) (by decide)
        · exact SparseCover.leaf rows 9 (by decide) (by decide)
  · apply SparseCover.split rows 2 (by decide)
    intro j
    fin_cases j
    · apply SparseCover.split rows 2 (by decide)
      intro j
      fin_cases j
      · exact SparseCover.leaf rows 4 (by decide) (by decide)
      · apply SparseCover.split rows 3 (by decide)
        intro j
        fin_cases j
        · exact SparseCover.leaf rows 0 (by decide) (by decide)
        · apply SparseCover.split rows 2 (by decide)
          intro j
          fin_cases j
          · exact SparseCover.leaf rows 19 (by decide) (by decide)
          · exact SparseCover.leaf rows 18 (by decide) (by decide)
        · exact SparseCover.leaf rows 12 (by decide) (by decide)
    · apply SparseCover.split rows 5 (by decide)
      intro j
      fin_cases j
      · apply SparseCover.split rows 3 (by decide)
        intro j
        fin_cases j
        · exact SparseCover.leaf rows 20 (by decide) (by decide)
        · exact SparseCover.leaf rows 0 (by decide) (by decide)
        · apply SparseCover.split rows 3 (by decide)
          intro j
          fin_cases j
          · exact SparseCover.leaf rows 22 (by decide) (by decide)
          · exact SparseCover.leaf rows 5 (by decide) (by decide)
          · exact SparseCover.leaf rows 17 (by decide) (by decide)
      · apply SparseCover.split rows 7 (by decide)
        intro j
        fin_cases j
        · exact SparseCover.leaf rows 8 (by decide) (by decide)
        · exact SparseCover.leaf rows 3 (by decide) (by decide)
        · exact SparseCover.leaf rows 21 (by decide) (by decide)
        · exact SparseCover.leaf rows 15 (by decide) (by decide)
        · exact SparseCover.leaf rows 13 (by decide) (by decide)
        · exact SparseCover.leaf rows 14 (by decide) (by decide)
        · apply SparseCover.split rows 3 (by decide)
          intro j
          fin_cases j
          · exact SparseCover.leaf rows 11 (by decide) (by decide)
          · exact SparseCover.leaf rows 23 (by decide) (by decide)
          · exact SparseCover.leaf rows 0 (by decide) (by decide)
      · exact SparseCover.leaf rows 6 (by decide) (by decide)
      · exact SparseCover.leaf rows 2 (by decide) (by decide)
      · exact SparseCover.leaf rows 10 (by decide) (by decide)

private abbrev Valid (r : SparseCover.Row) : Prop :=
  1 < r.d ∧ r.d ≤ m ∧ r.d ∣ A ∧ 2 ^ r.e ≡ 1 [MOD r.d] ∧
  3 ^ 5040 ≡ 1 [MOD r.d] ∧ r.d ∣ 2 ^ r.a * m + 1

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 8192 in
private theorem facts : ∀ i : Fin 24, Valid (rows i) := by decide

/-- One multiplier progression protects whole horizontal lines at interval 5040. -/
theorem full_rows (k l : ℕ) (hl : 5040 ∣ l) : Protected A m (2 ^ k * 3 ^ l) := by
  obtain ⟨i, hi⟩ := horizontal k
  have hk : k ≡ (rows i).a [MOD (rows i).e] := by simpa using hi
  obtain ⟨h1, hle, hA, htwo, hthree, hbase⟩ := facts i
  have hpow := power_mod_period htwo k
  rw [show k % (rows i).e = (rows i).a % (rows i).e from hk] at hpow
  have h2 := hpow.trans (power_mod_period htwo (rows i).a).symm
  have h3 := power_mod_period hthree l
  rw [Nat.mod_eq_zero_of_dvd hl, pow_zero] at h3
  have hh := ((h2.mul h3).mul_right m).add_right 1
  refine ⟨(rows i).d, h1, hle, hA, ?_⟩
  apply (Nat.ModEq.dvd_iff hh (dvd_refl _)).2
  simpa using hbase

end Erdos203Work.CommonShear
