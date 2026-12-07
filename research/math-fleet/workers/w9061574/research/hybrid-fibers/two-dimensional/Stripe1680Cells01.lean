import Stripe1680Data

namespace Erdos203Work.Stripe1680

open PeriodicDiagonal StripeCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def words0 : Fin 5 → ℕ :=
  ![0x3a0c82f0d02e,
    0x320cc2f0b833,
    0x390d02e0e432,
    0x340b82f0c83a,
    0x2e0dc2f0dc34]

private def factor0 (u v : ℕ) : ℕ :=
  digit (words0 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts0 (u v : ℕ) : Prop :=
  RowCheck (row (factor0 u v)) (193 + 5040 * u) (0 + 5040 * v) 25200

private theorem check0 : ∀ (u v : Fin 5), accepts0 u.val v.val := by decide

theorem cell0 : Cell A m 193 0 5040 := by
  apply split_cell (A := A) (m := m) (k := 193) (l := 0) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check0 u v)

private def words1 : Fin 5 → ℕ :=
  ![0x2e0dc2f0dc34,
    0x3a0c82f0d02e,
    0x320cc2f0b833,
    0x390d02e0e432,
    0x340b82f0c83a]

private def factor1 (u v : ℕ) : ℕ :=
  digit (words1 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts1 (u v : ℕ) : Prop :=
  RowCheck (row (factor1 u v)) (1453 + 5040 * u) (0 + 5040 * v) 25200

private theorem check1 : ∀ (u v : Fin 5), accepts1 u.val v.val := by decide

theorem cell1 : Cell A m 1453 0 5040 := by
  apply split_cell (A := A) (m := m) (k := 1453) (l := 0) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check1 u v)

private def words2 : Fin 5 → ℕ :=
  ![0x340b82f0c83a,
    0x2e0dc2f0dc34,
    0x3a0c82f0d02e,
    0x320cc2f0b833,
    0x390d02e0e432]

private def factor2 (u v : ℕ) : ℕ :=
  digit (words2 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts2 (u v : ℕ) : Prop :=
  RowCheck (row (factor2 u v)) (2713 + 5040 * u) (0 + 5040 * v) 25200

private theorem check2 : ∀ (u v : Fin 5), accepts2 u.val v.val := by decide

theorem cell2 : Cell A m 2713 0 5040 := by
  apply split_cell (A := A) (m := m) (k := 2713) (l := 0) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check2 u v)

private def words3 : Fin 5 → ℕ :=
  ![0x390d02e0e432,
    0x340b82f0c83a,
    0x2e0dc2f0dc34,
    0x3a0c82f0d02e,
    0x320cc2f0b833]

private def factor3 (u v : ℕ) : ℕ :=
  digit (words3 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts3 (u v : ℕ) : Prop :=
  RowCheck (row (factor3 u v)) (3973 + 5040 * u) (0 + 5040 * v) 25200

private theorem check3 : ∀ (u v : Fin 5), accepts3 u.val v.val := by decide

theorem cell3 : Cell A m 3973 0 5040 := by
  apply split_cell (A := A) (m := m) (k := 3973) (l := 0) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check3 u v)

private def words4 : Fin 5 → ℕ :=
  ![0x320e8340b82f,
    0x370d02e0dc2f,
    0x340b83a0c82f,
    0x2e0cc320cc2f,
    0x390c8390d02e]

private def factor4 (u v : ℕ) : ℕ :=
  digit (words4 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts4 (u v : ℕ) : Prop :=
  RowCheck (row (factor4 u v)) (613 + 5040 * u) (1680 + 5040 * v) 25200

private theorem check4 : ∀ (u v : Fin 5), accepts4 u.val v.val := by decide

theorem cell4 : Cell A m 613 1680 5040 := by
  apply split_cell (A := A) (m := m) (k := 613) (l := 1680) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check4 u v)

private def words5 : Fin 5 → ℕ :=
  ![0x390c8390d02e,
    0x320e8340b82f,
    0x370d02e0dc2f,
    0x340b83a0c82f,
    0x2e0cc320cc2f]

private def factor5 (u v : ℕ) : ℕ :=
  digit (words5 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts5 (u v : ℕ) : Prop :=
  RowCheck (row (factor5 u v)) (1873 + 5040 * u) (1680 + 5040 * v) 25200

private theorem check5 : ∀ (u v : Fin 5), accepts5 u.val v.val := by decide

theorem cell5 : Cell A m 1873 1680 5040 := by
  apply split_cell (A := A) (m := m) (k := 1873) (l := 1680) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check5 u v)

private def words6 : Fin 5 → ℕ :=
  ![0x2e0cc320cc2f,
    0x390c8390d02e,
    0x320e8340b82f,
    0x370d02e0dc2f,
    0x340b83a0c82f]

private def factor6 (u v : ℕ) : ℕ :=
  digit (words6 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts6 (u v : ℕ) : Prop :=
  RowCheck (row (factor6 u v)) (3133 + 5040 * u) (1680 + 5040 * v) 25200

private theorem check6 : ∀ (u v : Fin 5), accepts6 u.val v.val := by decide

theorem cell6 : Cell A m 3133 1680 5040 := by
  apply split_cell (A := A) (m := m) (k := 3133) (l := 1680) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check6 u v)

private def words7 : Fin 5 → ℕ :=
  ![0x340b83a0c82f,
    0x2e0cc320cc2f,
    0x390c8390d02e,
    0x320e8340b82f,
    0x370d02e0dc2f]

private def factor7 (u v : ℕ) : ℕ :=
  digit (words7 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts7 (u v : ℕ) : Prop :=
  RowCheck (row (factor7 u v)) (4393 + 5040 * u) (1680 + 5040 * v) 25200

private theorem check7 : ∀ (u v : Fin 5), accepts7 u.val v.val := by decide

theorem cell7 : Cell A m 4393 1680 5040 := by
  apply split_cell (A := A) (m := m) (k := 4393) (l := 1680) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check7 u v)

private def words8 : Fin 5 → ℕ :=
  ![0x2f0c4300f035,
    0x2f0d43c0c031,
    0x2f0f0310d430,
    0x2f0e0380e038,
    0x2f0c0350c43c]

private def factor8 (u v : ℕ) : ℕ :=
  digit (words8 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts8 (u v : ℕ) : Prop :=
  RowCheck (row (factor8 u v)) (91 + 5040 * u) (3360 + 5040 * v) 25200

private theorem check8 : ∀ (u v : Fin 5), accepts8 u.val v.val := by decide

theorem cell8 : Cell A m 91 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 91) (l := 3360) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check8 u v)

private def words9 : Fin 6 → ℕ :=
  ![0xa4290a4290a429,
    0x4290c42d0a4310b,
    0xa4290a4290a429,
    0x4310b4290c42d0a,
    0xa4290a4290a429,
    0x42d0a4310b4290c]

private def factor9 (u v : ℕ) : ℕ :=
  digit (words9 ⟨u % 6, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts9 (u v : ℕ) : Prop :=
  RowCheck (row (factor9 u v)) (103 + 15120 * u) (3360 + 15120 * v) 90720

private theorem check9 : ∀ (u v : Fin 6), accepts9 u.val v.val := by decide

theorem cell9 : Cell A m 103 3360 15120 := by
  apply split_cell (A := A) (m := m) (k := 103) (l := 3360) (H := 15120) (n := 6) (by decide)
  intro u v
  exact row_cell (row_valid _) (check9 u v)

end Erdos203Work.Stripe1680
