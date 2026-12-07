import Stripe1680Data
import Stripe1680Cells03
import Stripe1680Cells04
import Stripe1680Cells05

namespace Erdos203Work.Stripe1680

open PeriodicDiagonal StripeCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def words76 : Fin 7 → ℕ :=
  ![0x82328862248321c85,
    0x83000852180022482,
    0x890000020c8620887,
    0x2148921c8221883,
    0x87000832088500086,
    0x85000820008720c89,
    0x84208842108421084]

private def factor76 (u v : ℕ) : ℕ :=
  digit (words76 ⟨u % 7, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts76 (u v : ℕ) : Prop :=
  RowCheck (row (factor76 u v)) (12703 + 15120 * u) (3360 + 15120 * v) 105840 ∨
  (u = 1 ∧ v = 2) ∨
  (u = 1 ∧ v = 5) ∨
  (u = 2 ∧ v = 4) ∨
  (u = 2 ∧ v = 5) ∨
  (u = 3 ∧ v = 6) ∨
  (u = 4 ∧ v = 1) ∨
  (u = 4 ∧ v = 5) ∨
  (u = 5 ∧ v = 3) ∨
  (u = 5 ∧ v = 5)

private theorem check76 : ∀ (u v : Fin 7), accepts76 u.val v.val := by decide

theorem cell76 : Cell A m 12703 3360 15120 := by
  apply split_cell (A := A) (m := m) (k := 12703) (l := 3360) (H := 15120) (n := 7) (by decide)
  intro u v
  rcases check76 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩ | ⟨hu4, hv4⟩ | ⟨hu5, hv5⟩ | ⟨hu6, hv6⟩ | ⟨hu7, hv7⟩ | ⟨hu8, hv8⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell67
  · rw [hu1, hv1]
    exact cell68
  · rw [hu2, hv2]
    exact cell69
  · rw [hu3, hv3]
    exact cell70
  · rw [hu4, hv4]
    exact cell71
  · rw [hu5, hv5]
    exact cell72
  · rw [hu6, hv6]
    exact cell73
  · rw [hu7, hv7]
    exact cell74
  · rw [hu8, hv8]
    exact cell75

private def words77 : Fin 3 → ℕ :=
  ![0x1f08800,
    0x1f08800,
    0x1f08800]

private def factor77 (u v : ℕ) : ℕ :=
  digit (words77 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts77 (u v : ℕ) : Prop :=
  RowCheck (row (factor77 u v)) (2623 + 5040 * u) (3360 + 5040 * v) 15120 ∨
  (u = 0 ∧ v = 0) ∨
  (u = 1 ∧ v = 0) ∨
  (u = 2 ∧ v = 0)

private theorem check77 : ∀ (u v : Fin 3), accepts77 u.val v.val := by decide

theorem cell77 : Cell A m 2623 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 2623) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  rcases check77 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell65
  · rw [hu1, hv1]
    exact cell66
  · rw [hu2, hv2]
    exact cell76

private def words78 : Fin 3 → ℕ :=
  ![0x2207c21,
    0x2207c24,
    0x2107c25]

private def factor78 (u v : ℕ) : ℕ :=
  digit (words78 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts78 (u v : ℕ) : Prop :=
  RowCheck (row (factor78 u v)) (2791 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check78 : ∀ (u v : Fin 3), accepts78 u.val v.val := by decide

theorem cell78 : Cell A m 2791 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 2791) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check78 u v)

private def words79 : Fin 3 → ℕ :=
  ![0x1f08828,
    0x1f08020,
    0x1f08823]

private def factor79 (u v : ℕ) : ℕ :=
  digit (words79 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts79 (u v : ℕ) : Prop :=
  RowCheck (row (factor79 u v)) (2911 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check79 : ∀ (u v : Fin 3), accepts79 u.val v.val := by decide

theorem cell79 : Cell A m 2911 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 2911) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check79 u v)

private def words80 : Fin 2 → ℕ :=
  ![0x1f880,
    0x1f880]

private def factor80 (u v : ℕ) : ℕ :=
  digit (words80 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts80 (u v : ℕ) : Prop :=
  RowCheck (row (factor80 u v)) (73675 + 196560 * u) (89040 + 196560 * v) 393120

private theorem check80 : ∀ (u v : Fin 2), accepts80 u.val v.val := by decide

theorem cell80 : Cell A m 73675 89040 196560 := by
  apply split_cell (A := A) (m := m) (k := 73675) (l := 89040) (H := 196560) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check80 u v)

private def words81 : Fin 2 → ℕ :=
  ![0x1fc7e,
    0x1fc7e]

private def factor81 (u v : ℕ) : ℕ :=
  digit (words81 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts81 (u v : ℕ) : Prop :=
  RowCheck (row (factor81 u v)) (83755 + 196560 * u) (134400 + 196560 * v) 393120

private theorem check81 : ∀ (u v : Fin 2), accepts81 u.val v.val := by decide

theorem cell81 : Cell A m 83755 134400 196560 := by
  apply split_cell (A := A) (m := m) (k := 83755) (l := 134400) (H := 196560) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check81 u v)

private def words82 : Fin 39 → ℕ :=
  ![0x2707c5809c1f1782707c6309c1f16c2707c5a09c1f1642707c6009c1f1a82707c6d09c1f15c2707c5609c1f1742707c6b,
    0x5e07c6b1581f1946007c7d18c1f1685d07c641ac1f1606507c571e01f1645a07c5e1901f1585807c6015c1f18c5907c5d,
    0x5607c271641f09c5807c271901f09c6607c271741f09c6007c271681f09c5707c271a81f09c6907c271841f09c5b07c27,
    0x2707c5709c1f1682707c5809c1f18c2707c6109c1f1802707c6509c1f1582707c7709c1f16c2707c6609c1f1642707c77,
    0x6607c591801f1a85707c5d16c1f1786307c7c1641f19c6a07c561741f1605e07c661ec1f1806707c571581f16c5807c63,
    0x6307c271b41f09c5e07c271941f09c5807c2716c1f09c6e07c271641f09c5d07c271ac1f09c5607c271901f09c5707c27,
    0x2707c5c09c1f1702707c5b09c1f1702707c5609c1f1702707c5c09c1f1702707c5c09c1f1702707c5c09c1f1682707c5c,
    0x6007c631601f15c5a07c661781f1586707c5b18c1f1745707c591981f1905607c6016c1f1605d07c5a1641f1786407c67,
    0x5907c271681f09c6707c2715c1f09c6007c271981f09c5807c271581f09c6e07c271e41f09c5e07c2716c1f09c6107c27,
    0x2707c5f09c1f1582707c5f09c1f17c2707c5f09c1f17c2707c5809c1f1742707c5709c1f17c2707c5909c1f17c2707c5e,
    0x5d07c561981f18c5b07c641601f1845907c651581f15c6307c5e1901f1686107c5d1941f1985707c5b1781f1605a07c59,
    0x6907c271741f09c6307c271801f09c5607c271781f09c5907c2715c1f09c5807c2719c1f09c6d07c271681f09c6607c27,
    0x2707c6d09c1f16c2707c6009c1f1642707c6909c1f1682707c6309c1f1782707c5809c1f1942707c5d09c1f1582707c57,
    0x6d07c5815c1f1785607c631741f16c6b07c5a1601f1645e07c6018c1f1a85b07c6d1681f15c5907c561801f1746a07c6b,
    0x5e07c271581f09c6007c2718c1f09c5d07c271ac1f09c6507c270001f09c5a07c271901f09c5807c2715c1f09c5907c27,
    0x2707c5d09c1f1802707c5a09c1f15c2707c6a09c1f1a42707c6109c1f16c2707c5609c1f1642707c5809c1f1902707c66,
    0x7a07c5716c1f1686607c581641f18c0007c6115c1f1805a07c651601f1586307c7a1841f16c6007c661941f1645607c79,
    0x6607c271801f09c5707c2716c1f09c6307c271641f09c6a07c271741f09c5e07c271ec1f09c6707c271581f09c5807c27,
    0x2707c5b09c1f1b82707c5909c1f1742707c6b09c1f1582707c6409c1f15c2707c6309c1f1b42707c5e09c1f1942707c58,
    0x5c07c5c1701f1705c07c5b1681f1705c07c561701f1705c07c5c16c1f1705c07c5c1581f1705c07c5c1701f1685c07c5c,
    0x6007c271601f09c5a07c271781f09c6707c2718c1f09c5707c271981f09c5607c2716c1f09c5d07c271641f09c6407c27,
    0x2707c6609c1f1602707c5609c1f1b82707c7809c1f1782707c5b09c1f1842707c5909c1f1682707c6709c1f15c2707c60,
    0x5707c5f17c1f1585907c5f17c1f17c5e07c5f17c1f17c5607c5817c1f1745f07c5717c1f17c5f07c591601f17c5d07c5e,
    0x5d07c271981f09c5b07c271601f09c5907c271581f09c6307c271901f09c6107c271941f09c5707c271781f09c5a07c27,
    0x2707c5e09c1f1642707c5709c1f1602707c6709c1f1b42707c5a09c1f1982707c6909c1f1742707c6309c1f1802707c56,
    0x5807c6d1941f16c5d07c601581f1645707c691b41f1685b07c631801f1785907c581a41f1945a07c5d18c1f1585e07c57,
    0x6d07c2715c1f09c5607c271741f09c6b07c271601f09c5e07c2718c1f09c5b07c271681f09c5907c271801f09c6a07c27,
    0x2707c6b09c1f1942707c7809c1f1682707c6409c1f1602707c5709c1f1642707c5e09c1f1582707c6009c1f18c2707c5d,
    0x5607c5d1641f1805807c5a1901f15c6607c6a1741f1a46007c611681f16c5707c561a81f1646907c581841f1905b07c66,
    0x7707c2716c1f09c6607c271641f09c7707c2715c1f09c5a07c271601f09c6307c271841f09c6007c271941f09c5607c27,
    0x2707c5909c1f1a82707c5d09c1f1782707c7c09c1f19c2707c5609c1f1602707c6609c1f1802707c5709c1f16c2707c63,
    0x6307c5b1b41f1b85e07c591941f1745807c6b16c1f1586e07c641641f15c5d07c631ac1f1b45607c5e1901f1945707c58,
    0x5c07c271701f09c5c07c271681f09c5c07c271701f09c5c07c2716c1f09c5c07c271581f09c5c07c271701f09c5c07c27,
    0x2707c6309c1f15c2707c6609c1f1582707c5b09c1f1742707c5909c1f1902707c6009c1f1602707c5a09c1f1782707c67,
    0x5907c661681f1606707c5615c1f1b86007c791981f1785807c5b1581f1846e07c591e01f1685e07c6716c1f15c6107c60,
    0x5707c2717c1f09c5907c2717c1f09c5e07c2717c1f09c5607c2717c1f09c5f07c2717c1f09c5f07c271601f09c5d07c27,
    0x2707c5609c1f18c2707c6409c1f1842707c6509c1f15c2707c5e09c1f1682707c5d09c1f1982707c5b09c1f1602707c59,
    0x6907c5e1741f1646307c571801f1605607c671781f1b45907c5a15c1f1985807c6919c1f1746d07c631681f1806607c56,
    0x5807c271941f09c5d07c271581f09c5707c271b41f09c5b07c271801f09c5907c271a41f09c5a07c2718c1f09c5e07c27]

private def factor82 (u v : ℕ) : ℕ :=
  digit (words82 ⟨u % 39, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts82 (u v : ℕ) : Prop :=
  RowCheck (row (factor82 u v)) (3115 + 5040 * u) (3360 + 5040 * v) 196560 ∨
  (u = 14 ∧ v = 17) ∨
  (u = 16 ∧ v = 26)

private theorem check82Rows0 : ∀ (j : Fin 17) (v : Fin 39),
    accepts82 (0 + j.val) v.val := by decide

private theorem check82Rows17 : ∀ (j : Fin 17) (v : Fin 39),
    accepts82 (17 + j.val) v.val := by decide

private theorem check82Rows34 : ∀ (j : Fin 5) (v : Fin 39),
    accepts82 (34 + j.val) v.val := by decide

private theorem check82 (u v : Fin 39) : accepts82 u.val v.val := by
  by_cases bound0 : u.val < 17
  · let j : Fin 17 := ⟨u.val - 0, by omega⟩
    have heq : 0 + j.val = u.val := by dsimp [j]; omega
    simpa only [heq] using check82Rows0 j v
  by_cases bound1 : u.val < 34
  · let j : Fin 17 := ⟨u.val - 17, by omega⟩
    have heq : 17 + j.val = u.val := by dsimp [j]; omega
    simpa only [heq] using check82Rows17 j v
  let j : Fin 5 := ⟨u.val - 34, by omega⟩
  have heq : 34 + j.val = u.val := by dsimp [j]; omega
  simpa only [heq] using check82Rows34 j v

theorem cell82 : Cell A m 3115 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 3115) (l := 3360) (H := 5040) (n := 39) (by decide)
  intro u v
  rcases check82 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell80
  · rw [hu1, hv1]
    exact cell81

private def words83 : Fin 3 → ℕ :=
  ![0x2207c24,
    0x2107c27,
    0x2207c21]

private def factor83 (u v : ℕ) : ℕ :=
  digit (words83 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts83 (u v : ℕ) : Prop :=
  RowCheck (row (factor83 u v)) (3295 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check83 : ∀ (u v : Fin 3), accepts83 u.val v.val := by decide

theorem cell83 : Cell A m 3295 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 3295) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check83 u v)

private def words84 : Fin 3 → ℕ :=
  ![0x1f08c28,
    0x1f08020,
    0x1f0a023]

private def factor84 (u v : ℕ) : ℕ :=
  digit (words84 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts84 (u v : ℕ) : Prop :=
  RowCheck (row (factor84 u v)) (3451 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check84 : ∀ (u v : Fin 3), accepts84 u.val v.val := by decide

theorem cell84 : Cell A m 3451 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 3451) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check84 u v)

private def words85 : Fin 3 → ℕ :=
  ![0x1f08020,
    0x1f08823,
    0x1f08828]

private def factor85 (u v : ℕ) : ℕ :=
  digit (words85 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts85 (u v : ℕ) : Prop :=
  RowCheck (row (factor85 u v)) (3631 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check85 : ∀ (u v : Fin 3), accepts85 u.val v.val := by decide

theorem cell85 : Cell A m 3631 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 3631) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check85 u v)

private def words86 : Fin 11 → ℕ :=
  ![0x401183e12c471104814c3f13842,
    0x4b13c471304110044128530f83f,
    0x410fc481144c0f8491104b14c40,
    0x480f8450fc40118491044411c42,
    0x531144b1044a0fc4911c3e10042,
    0x4514c4f1003e11c490fc5115041,
    0x3e1504a11c4e1204112c400fc42,
    0x3f110401184b138490f84f11442,
    0x4a1203f0f853144491004510442,
    0x4c100461103f104491144712c3e,
    0x5210452144441483e1184812842]

private def factor86 (u v : ℕ) : ℕ :=
  digit (words86 ⟨u % 11, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts86 (u v : ℕ) : Prop :=
  RowCheck (row (factor86 u v)) (3745 + 5040 * u) (3360 + 5040 * v) 55440

private theorem check86 : ∀ (u v : Fin 11), accepts86 u.val v.val := by decide

theorem cell86 : Cell A m 3745 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 3745) (l := 3360) (H := 5040) (n := 11) (by decide)
  intro u v
  exact row_cell (row_valid _) (check86 u v)

private def words87 : Fin 9 → ℕ :=
  ![0x10607d064181f4190607d06,
    0x10407c274241f09d0807c27,
    0x2707d0409c1f4202707d09,
    0x10707d0741c1f41d0707d07,
    0x10907c274201f09d0407c27,
    0x2707d0809c1f4242707d04,
    0x10507d054141f4150507d05,
    0x10807c274101f09d0907c27,
    0x2707d0909c1f4102707d08]

private def factor87 (u v : ℕ) : ℕ :=
  digit (words87 ⟨u % 9, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts87 (u v : ℕ) : Prop :=
  RowCheck (row (factor87 u v)) (3835 + 5040 * u) (3360 + 5040 * v) 45360

private theorem check87 : ∀ (u v : Fin 9), accepts87 u.val v.val := by decide

theorem cell87 : Cell A m 3835 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 3835) (l := 3360) (H := 5040) (n := 9) (by decide)
  intro u v
  exact row_cell (row_valid _) (check87 u v)

private def words88 : Fin 2 → ℕ :=
  ![0x1d073,
    0x1d073]

private def factor88 (u v : ℕ) : ℕ :=
  digit (words88 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts88 (u v : ℕ) : Prop :=
  RowCheck (row (factor88 u v)) (18991 + 60480 * u) (18480 + 60480 * v) 120960

private theorem check88 : ∀ (u v : Fin 2), accepts88 u.val v.val := by decide

theorem cell88 : Cell A m 18991 18480 60480 := by
  apply split_cell (A := A) (m := m) (k := 18991) (l := 18480) (H := 60480) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check88 u v)

private def words89 : Fin 12 → ℕ :=
  ![0x881f1c02207c2b0881f0a82207c2c,
    0x881f0a82207c2c0881f1bc2207c2b,
    0x881f0942207c250881f0942207c25,
    0x881f0a82207c2c0881f0002207c2b,
    0x881f1c42207c2b0881f0a82207c2c,
    0x881f0942207c250881f0942207c25,
    0x881f1c02207c2b0881f0a82207c2c,
    0x881f0a82207c2c0881f1c82207c2b,
    0x881f0942207c250881f0942207c25,
    0x881f0a82207c2c0881f1bc2207c2b,
    0x881f1c42207c2b0881f0a82207c2c,
    0x881f0942207c250881f0942207c25]

private def factor89 (u v : ℕ) : ℕ :=
  digit (words89 ⟨u % 12, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts89 (u v : ℕ) : Prop :=
  RowCheck (row (factor89 u v)) (3871 + 5040 * u) (3360 + 5040 * v) 60480 ∨
  (u = 3 ∧ v = 3)

private theorem check89 : ∀ (u v : Fin 12), accepts89 u.val v.val := by decide

theorem cell89 : Cell A m 3871 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 3871) (l := 3360) (H := 5040) (n := 12) (by decide)
  intro u v
  rcases check89 u v with h | ⟨hu0, hv0⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell88

private def words90 : Fin 3 → ℕ :=
  ![0x1f08020,
    0x1f0a023,
    0x1f08c28]

private def factor90 (u v : ℕ) : ℕ :=
  digit (words90 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts90 (u v : ℕ) : Prop :=
  RowCheck (row (factor90 u v)) (4171 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check90 : ∀ (u v : Fin 3), accepts90 u.val v.val := by decide

theorem cell90 : Cell A m 4171 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 4171) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check90 u v)

private def words91 : Fin 3 → ℕ :=
  ![0x1f2c4af,
    0x1f2bcb0,
    0x1f2c0b1]

private def factor91 (u v : ℕ) : ℕ :=
  digit (words91 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts91 (u v : ℕ) : Prop :=
  RowCheck (row (factor91 u v)) (19363 + 85680 * u) (53760 + 85680 * v) 257040

private theorem check91 : ∀ (u v : Fin 3), accepts91 u.val v.val := by decide

theorem cell91 : Cell A m 19363 53760 85680 := by
  apply split_cell (A := A) (m := m) (k := 19363) (l := 53760) (H := 85680) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check91 u v)

private def words92 : Fin 3 → ℕ :=
  ![0xb407cb2,
    0xb007cb3,
    0xb307cb0]

private def factor92 (u v : ℕ) : ℕ :=
  digit (words92 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts92 (u v : ℕ) : Prop :=
  RowCheck (row (factor92 u v)) (34483 + 85680 * u) (33600 + 85680 * v) 257040

private theorem check92 : ∀ (u v : Fin 3), accepts92 u.val v.val := by decide

theorem cell92 : Cell A m 34483 33600 85680 := by
  apply split_cell (A := A) (m := m) (k := 34483) (l := 33600) (H := 85680) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check92 u v)

private def words93 : Fin 5 → ℕ :=
  ![0xb52d42f2d4b5,
    0xb92dc2f2d8ba,
    0x3b0ec2f0ec3b,
    0xb72d82f2e0ba,
    0xb62e02f2e4ba]

private def factor93 (u v : ℕ) : ℕ :=
  digit (words93 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts93 (u v : ℕ) : Prop :=
  RowCheck (row (factor93 u v)) (39523 + 85680 * u) (73920 + 85680 * v) 428400

private theorem check93 : ∀ (u v : Fin 5), accepts93 u.val v.val := by decide

theorem cell93 : Cell A m 39523 73920 85680 := by
  apply split_cell (A := A) (m := m) (k := 39523) (l := 73920) (H := 85680) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check93 u v)

private def words94 : Fin 13 → ℕ :=
  ![0x5915cbb2ec6a2ecbb19c61190bb158bb,
    0xc719c612f86415c5930c561945a2f0c8,
    0xc631cc3304c5158c41686715c652f459,
    0x57300561845a164c2190bf2f06a194c8,
    0xc41686431c5730cc0304bc19c6116456,
    0x651a8c219c59314be2f05715864168c8,
    0xc2194c61a8bf190563105a2f45918457,
    0x642f86515867168c72fcc0318c5308c8,
    0x563105a194bc2f8c515c64164bf19c61,
    0xbf2f4591906519c61308c71a85615c5a,
    0x6130c572fcc6194c115859168c019067,
    0x6a164c03085631057184c130cc7318c8,
    0x671586a168c3318bd164be2fc5731cc8]

private def factor94 (u v : ℕ) : ℕ :=
  digit (words94 ⟨u % 13, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts94 (u v : ℕ) : Prop :=
  RowCheck (row (factor94 u v)) (69763 + 85680 * u) (73920 + 85680 * v) 1113840

private theorem check94 : ∀ (u v : Fin 13), accepts94 u.val v.val := by decide

theorem cell94 : Cell A m 69763 73920 85680 := by
  apply split_cell (A := A) (m := m) (k := 69763) (l := 73920) (H := 85680) (n := 13) (by decide)
  intro u v
  exact row_cell (row_valid _) (check94 u v)

private def words95 : Fin 3 → ℕ :=
  ![0x1f350d3,
    0x1f350d3,
    0x1f350d3]

private def factor95 (u v : ℕ) : ℕ :=
  digit (words95 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts95 (u v : ℕ) : Prop :=
  RowCheck (row (factor95 u v)) (84883 + 85680 * u) (8400 + 85680 * v) 257040

private theorem check95 : ∀ (u v : Fin 3), accepts95 u.val v.val := by decide

theorem cell95 : Cell A m 84883 8400 85680 := by
  apply split_cell (A := A) (m := m) (k := 84883) (l := 8400) (H := 85680) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check95 u v)

private def words96 : Fin 17 → ℕ :=
  ![0x8f23092234902709e24c972589527c94280912748e,
    0x95240a12309726c9c244922588e2789f2349323ca6,
    0x91264942808e2308d254a5258a626c9d23c922409e,
    0x9b2949d24898264002309c2589123c9025c942388d,
    0x9a24c98244952689a2689a2309a2689a2689a2689a,
    0x9828c8d2389425c9023c932589c2309b2449e2489d,
    0x992549e2409223c91290a9258002708d2308e24c94,
    0x9027c0023c99234a926c8e258922509c2609723091,
    0x8c23c8e274a929c9428099244972609326c9023492,
    0x9e2508c27ca2248972848d2589d240992389c28c8f,
    0x9d234972948c278a22389024ca3248912508f27099,
    0x9223895264a12408c274942589e2348f2949b25c93,
    0x9c298902508d29c922648c2548f25c8e2a09d244a4,
    0xa8260002789d29c8e25c8f2588c2649224c8d25090,
    0x8e2449c24ca829c8f2349e258942748c240a226498,
    0x8d274992708f250a0248a825890238a42548c28497,
    0x932788f25491238992409d2588d29897248a30008c]

private def factor96 (u v : ℕ) : ℕ :=
  digit (words96 ⟨u % 17, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts96 (u v : ℕ) : Prop :=
  RowCheck (row (factor96 u v)) (4243 + 5040 * u) (3360 + 5040 * v) 85680 ∨
  (u = 3 ∧ v = 10) ∨
  (u = 6 ∧ v = 6) ∨
  (u = 7 ∧ v = 14) ∨
  (u = 13 ∧ v = 14) ∨
  (u = 16 ∧ v = 1)

private theorem check96 : ∀ (u v : Fin 17), accepts96 u.val v.val := by decide

theorem cell96 : Cell A m 4243 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 4243) (l := 3360) (H := 5040) (n := 17) (by decide)
  intro u v
  rcases check96 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩ | ⟨hu4, hv4⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell91
  · rw [hu1, hv1]
    exact cell92
  · rw [hu2, hv2]
    exact cell93
  · rw [hu3, hv3]
    exact cell94
  · rw [hu4, hv4]
    exact cell95

private def words97 : Fin 3 → ℕ :=
  ![0x2207c21,
    0x2207c24,
    0x2107c26]

private def factor97 (u v : ℕ) : ℕ :=
  digit (words97 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts97 (u v : ℕ) : Prop :=
  RowCheck (row (factor97 u v)) (4303 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check97 : ∀ (u v : Fin 3), accepts97 u.val v.val := by decide

theorem cell97 : Cell A m 4303 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 4303) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check97 u v)

end Erdos203Work.Stripe1680
