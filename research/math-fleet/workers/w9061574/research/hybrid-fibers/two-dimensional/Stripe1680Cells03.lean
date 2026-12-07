import Stripe1680Data
import Stripe1680Cells01
import Stripe1680Cells02

namespace Erdos203Work.Stripe1680

open PeriodicDiagonal StripeCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def words11 : Fin 4 → ℕ :=
  ![0x4a1284a128,
    0x4992749927,
    0x4a1284a128,
    0x49d2649d26]

private def factor11 (u v : ℕ) : ℕ :=
  digit (words11 ⟨u % 4, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts11 (u v : ℕ) : Prop :=
  RowCheck (row (factor11 u v)) (25303 + 60480 * u) (3360 + 60480 * v) 241920

private theorem check11 : ∀ (u v : Fin 4), accepts11 u.val v.val := by decide

theorem cell11 : Cell A m 25303 3360 60480 := by
  apply split_cell (A := A) (m := m) (k := 25303) (l := 3360) (H := 60480) (n := 4) (by decide)
  intro u v
  exact row_cell (row_valid _) (check11 u v)

private def words12 : Fin 4 → ℕ :=
  ![0x4a1284a128,
    0x4a52a4a52a,
    0x4a1284a128,
    0x4a9294a929]

private def factor12 (u v : ℕ) : ℕ :=
  digit (words12 ⟨u % 4, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts12 (u v : ℕ) : Prop :=
  RowCheck (row (factor12 u v)) (25303 + 60480 * u) (18480 + 60480 * v) 241920

private theorem check12 : ∀ (u v : Fin 4), accepts12 u.val v.val := by decide

theorem cell12 : Cell A m 25303 18480 60480 := by
  apply split_cell (A := A) (m := m) (k := 25303) (l := 18480) (H := 60480) (n := 4) (by decide)
  intro u v
  exact row_cell (row_valid _) (check12 u v)

private def words13 : Fin 2 → ℕ :=
  ![0x4a073,
    0x4ac73]

private def factor13 (u v : ℕ) : ℕ :=
  digit (words13 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts13 (u v : ℕ) : Prop :=
  RowCheck (row (factor13 u v)) (25303 + 60480 * u) (33600 + 60480 * v) 120960

private theorem check13 : ∀ (u v : Fin 2), accepts13 u.val v.val := by decide

theorem cell13 : Cell A m 25303 33600 60480 := by
  apply split_cell (A := A) (m := m) (k := 25303) (l := 33600) (H := 60480) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check13 u v)

private def words14 : Fin 7 → ℕ :=
  ![0x892192f2092c21c83,
    0x84210822108421084,
    0x12e208852188920c87,
    0x8220ccc21c8621489,
    0x872152e4b48321882,
    0x832a8aa2248520886,
    0x8521d2d20c822252f]

private def factor14 (u v : ℕ) : ℕ :=
  digit (words14 ⟨u % 7, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts14 (u v : ℕ) : Prop :=
  RowCheck (row (factor14 u v)) (25303 + 60480 * u) (48720 + 60480 * v) 423360

private theorem check14 : ∀ (u v : Fin 7), accepts14 u.val v.val := by decide

theorem cell14 : Cell A m 25303 48720 60480 := by
  apply split_cell (A := A) (m := m) (k := 25303) (l := 48720) (H := 60480) (n := 7) (by decide)
  intro u v
  exact row_cell (row_valid _) (check14 u v)

private def words15 : Fin 4 → ℕ :=
  ![0x4ad314ad30,
    0x4a52a4a52a,
    0x4ad314ad30,
    0x4a9294a929]

private def factor15 (u v : ℕ) : ℕ :=
  digit (words15 ⟨u % 4, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts15 (u v : ℕ) : Prop :=
  RowCheck (row (factor15 u v)) (55543 + 60480 * u) (3360 + 60480 * v) 241920

private theorem check15 : ∀ (u v : Fin 4), accepts15 u.val v.val := by decide

theorem cell15 : Cell A m 55543 3360 60480 := by
  apply split_cell (A := A) (m := m) (k := 55543) (l := 3360) (H := 60480) (n := 4) (by decide)
  intro u v
  exact row_cell (row_valid _) (check15 u v)

private def words16 : Fin 21 → ℕ :=
  ![0x832188221c8547d2d20c862088721532454832188221c854d91c,
    0x852088620caa2a88921482218832a8aa224852088620caa2a889,
    0x822251c2148747c83208894cc8521d2d20c8222515214874b483,
    0x13421c832248647c824548720c89219342091c21c83224864d082,
    0x8421084210842088421084210842108221084210842108420884,
    0x8920c874cc82214862248321d15208852188920c874708221486,
    0x86214892088333087218852248220ccc21c86214892088333087,
    0x832188221c8547d2d20c862088721536454832188221c854c91c,
    0x852088620caa2a88921482218832a8aa224852088620caa2a889,
    0x822251c2148747c83208894c88521d2d20c8222515214874b483,
    0x13421c832248647c824548720c89219342091c21c83224864d082,
    0x8421084210842088421084210842108221084210842108420884,
    0x8920c874d482214862248321d15208852188920c874708221486,
    0x86214892088333087218852248220ccc21c86214892088333087,
    0x832188221c8547d2d20c862088721533454832188221c854cd1c,
    0x852088620caa2a88921482218832a8aa224852088620caa2a889,
    0x822251c2148747c83208894d88521d2d20c8222515214874b483,
    0x13321c832248647c824548720c89219332091c21c83224864cc82,
    0x8421084210842088421084210842108221084210842108420884,
    0x8920c874d882214862248321d15208852188920c874708221486,
    0x86214892088333087218852248220ccc21c86214892088333087]

private def factor16 (u v : ℕ) : ℕ :=
  digit (words16 ⟨u % 21, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts16 (u v : ℕ) : Prop :=
  RowCheck (row (factor16 u v)) (55543 + 60480 * u) (18480 + 60480 * v) 1270080

private theorem check16 : ∀ (u v : Fin 21), accepts16 u.val v.val := by decide

theorem cell16 : Cell A m 55543 18480 60480 := by
  apply split_cell (A := A) (m := m) (k := 55543) (l := 18480) (H := 60480) (n := 21) (by decide)
  intro u v
  exact row_cell (row_valid _) (check16 u v)

private def words17 : Fin 8 → ℕ :=
  ![0x1cd2a1cd2a1cd2a1cd2a,
    0x1cd381cd381cd381cd37,
    0x1cd291cd291cd291cd29,
    0x1cd391cd3a1cd3b1cd37,
    0x1cd2a1cd2a1cd2a1cd2a,
    0x1cd381cd381cd381cd37,
    0x1cd291cd291cd291cd29,
    0x1cd391cd3a1cd3b1cd37]

private def factor17 (u v : ℕ) : ℕ :=
  digit (words17 ⟨u % 8, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts17 (u v : ℕ) : Prop :=
  RowCheck (row (factor17 u v)) (55543 + 60480 * u) (33600 + 60480 * v) 483840

private theorem check17 : ∀ (u v : Fin 8), accepts17 u.val v.val := by decide

theorem cell17 : Cell A m 55543 33600 60480 := by
  apply split_cell (A := A) (m := m) (k := 55543) (l := 33600) (H := 60480) (n := 8) (by decide)
  intro u v
  exact row_cell (row_valid _) (check17 u v)

private def words18 : Fin 25 → ℕ :=
  ![0x13d5142f541414f5520bd4d5053d5082f53d414f5470bd4e4f13d5202f50141,
    0x13d5442f505464f5510bd415193d5442f505464f5490bd3e4f13d5442f50544,
    0x13d5182f5294b4f5460bd515253d5182f545474f5460bd514f13d5182f52144,
    0x13d5042f4fd4d4f5410bd3f5013d5042f4fd4f4f5410bd3f4f13d5042f4fd44,
    0x13d50c2f50d434f5430bd435093d50c2f50d434f5430bd434f13d4f82f50d43,
    0x13d5202f539414f54b0bd405053d51c2f525414f5450bd4d4f13d5082f53d41,
    0x13d5442f505464f5490bd415193d5442f505454f5510bd414f13d5442f4f944,
    0x13d5182f521534f5460bd4a51d3d5182f5454c4f5460bd514f13d5182f5453e,
    0x13d5042f519484f5410bd465493d5042f5194d4f5410bd464f13d5042f51944,
    0x13d4f82f50d434f5400bd4350d3d50c2f50d434f5430bd434f13d50c2f50d43,
    0x13d52c2f525414f5420bd4f5053d5302f539414f5520bd404f13d5282f54141,
    0x13d5442f4f9454f5510bd415193d5442f505464f5510bd414f13d5242f50544,
    0x13d5182f5453e4f5460bd485313d5182f529494f5460bd514f13d5182f54544,
    0x13d5042f519404f5410bd465213d5042f5194e4f5410bd464f13d5042f51944,
    0x13d50c2f50d424f53e0bd4350d3d50c2f50d434f5400bd434f13d50c2f50d43,
    0x13d51c2f501414f54c0bd505053d5202f535414f5420bd494f13d5142f53941,
    0x13d5442f505464f5510bd3e5193d5242f505464f5510bd414f13d5442f50544,
    0x13d5182f545494f5460bd514f93d5182f5214b4f5460bd4a4f13d5182f54544,
    0x13d5042f5193f4f5410bd464fd3d5042f5193f4f5410bd464f13d5042f5193f,
    0x13d5002f50d434f5430bd4350d3d4f82f50d424f5430bd434f13d50c2f50d43,
    0x13d5082f53d414f54a0bd495053d5142f501414f5480bd504f13d51c2f53541,
    0x13d5242f505464f5510bd415153d5442f4f9464f5510bd414f13d5442f50544,
    0x13d5182f545534f5460bd5152d3d5182f5453e4f5460bd484f13d5182f52944,
    0x13d4fc2f5194f4f53f0bd465393d4fc2f519534f53f0bd464f13d4fc2f51940,
    0x13d50c2f50d434f5430bd4350d3d5002f50d434f53e0bd434f13d50c2f50d42]

private def factor18 (u v : ℕ) : ℕ :=
  digit (words18 ⟨u % 25, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts18 (u v : ℕ) : Prop :=
  RowCheck (row (factor18 u v)) (55543 + 60480 * u) (48720 + 60480 * v) 1512000

private theorem check18 : ∀ (u v : Fin 25), accepts18 u.val v.val := by decide

theorem cell18 : Cell A m 55543 48720 60480 := by
  apply split_cell (A := A) (m := m) (k := 55543) (l := 48720) (H := 60480) (n := 25) (by decide)
  intro u v
  exact row_cell (row_valid _) (check18 u v)

private def words19 : Fin 4 → ℕ :=
  ![0xa4290a429,
    0x0,
    0xa4290a429,
    0x0]

private def factor19 (u v : ℕ) : ℕ :=
  digit (words19 ⟨u % 4, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts19 (u v : ℕ) : Prop :=
  RowCheck (row (factor19 u v)) (10183 + 15120 * u) (3360 + 15120 * v) 60480 ∨
  (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 1) ∨
  (u = 1 ∧ v = 2) ∨
  (u = 1 ∧ v = 3) ∨
  (u = 3 ∧ v = 0) ∨
  (u = 3 ∧ v = 1) ∨
  (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 3)

private theorem check19 : ∀ (u v : Fin 4), accepts19 u.val v.val := by decide

theorem cell19 : Cell A m 10183 3360 15120 := by
  apply split_cell (A := A) (m := m) (k := 10183) (l := 3360) (H := 15120) (n := 4) (by decide)
  intro u v
  rcases check19 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩ | ⟨hu4, hv4⟩ | ⟨hu5, hv5⟩ | ⟨hu6, hv6⟩ | ⟨hu7, hv7⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell11
  · rw [hu1, hv1]
    exact cell12
  · rw [hu2, hv2]
    exact cell13
  · rw [hu3, hv3]
    exact cell14
  · rw [hu4, hv4]
    exact cell15
  · rw [hu5, hv5]
    exact cell16
  · rw [hu6, hv6]
    exact cell17
  · rw [hu7, hv7]
    exact cell18

private def words20 : Fin 3 → ℕ :=
  ![0x1f08800,
    0x1f08800,
    0x1f08800]

private def factor20 (u v : ℕ) : ℕ :=
  digit (words20 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts20 (u v : ℕ) : Prop :=
  RowCheck (row (factor20 u v)) (103 + 5040 * u) (3360 + 5040 * v) 15120 ∨
  (u = 0 ∧ v = 0) ∨
  (u = 1 ∧ v = 0) ∨
  (u = 2 ∧ v = 0)

private theorem check20 : ∀ (u v : Fin 3), accepts20 u.val v.val := by decide

theorem cell20 : Cell A m 103 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 103) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  rcases check20 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell9
  · rw [hu1, hv1]
    exact cell10
  · rw [hu2, hv2]
    exact cell19

private def words21 : Fin 3 → ℕ :=
  ![0x1f08c28,
    0x1f08020,
    0x1f0a023]

private def factor21 (u v : ℕ) : ℕ :=
  digit (words21 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts21 (u v : ℕ) : Prop :=
  RowCheck (row (factor21 u v)) (211 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check21 : ∀ (u v : Fin 3), accepts21 u.val v.val := by decide

theorem cell21 : Cell A m 211 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 211) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check21 u v)

private def words22 : Fin 3 → ℕ :=
  ![0x2207c24,
    0x2107c25,
    0x2207c21]

private def factor22 (u v : ℕ) : ℕ :=
  digit (words22 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts22 (u v : ℕ) : Prop :=
  RowCheck (row (factor22 u v)) (271 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check22 : ∀ (u v : Fin 3), accepts22 u.val v.val := by decide

theorem cell22 : Cell A m 271 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 271) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check22 u v)

private def words23 : Fin 3 → ℕ :=
  ![0x1f08020,
    0x1f08823,
    0x1f08828]

private def factor23 (u v : ℕ) : ℕ :=
  digit (words23 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts23 (u v : ℕ) : Prop :=
  RowCheck (row (factor23 u v)) (391 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check23 : ∀ (u v : Fin 3), accepts23 u.val v.val := by decide

theorem cell23 : Cell A m 391 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 391) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check23 u v)

private def words24 : Fin 3 → ℕ :=
  ![0x2107c27,
    0x2207c21,
    0x2207c24]

private def factor24 (u v : ℕ) : ℕ :=
  digit (words24 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts24 (u v : ℕ) : Prop :=
  RowCheck (row (factor24 u v)) (775 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check24 : ∀ (u v : Fin 3), accepts24 u.val v.val := by decide

theorem cell24 : Cell A m 775 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 775) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check24 u v)

private def words25 : Fin 5 → ℕ :=
  ![0x2f0e0380e038,
    0x2f0c0350c43c,
    0x2f0c4300f035,
    0x2f0d43c0c031,
    0x2f0f0310d430]

private def factor25 (u v : ℕ) : ℕ :=
  digit (words25 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts25 (u v : ℕ) : Prop :=
  RowCheck (row (factor25 u v)) (811 + 5040 * u) (3360 + 5040 * v) 25200

private theorem check25 : ∀ (u v : Fin 5), accepts25 u.val v.val := by decide

theorem cell25 : Cell A m 811 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 811) (l := 3360) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check25 u v)

private def words26 : Fin 3 → ℕ :=
  ![0x1f08020,
    0x1f0a023,
    0x1f08c28]

private def factor26 (u v : ℕ) : ℕ :=
  digit (words26 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts26 (u v : ℕ) : Prop :=
  RowCheck (row (factor26 u v)) (931 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check26 : ∀ (u v : Fin 3), accepts26 u.val v.val := by decide

theorem cell26 : Cell A m 931 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 931) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check26 u v)

private def words27 : Fin 3 → ℕ :=
  ![0x1f08823,
    0x1f08828,
    0x1f08020]

private def factor27 (u v : ℕ) : ℕ :=
  digit (words27 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts27 (u v : ℕ) : Prop :=
  RowCheck (row (factor27 u v)) (1111 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check27 : ∀ (u v : Fin 3), accepts27 u.val v.val := by decide

theorem cell27 : Cell A m 1111 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1111) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check27 u v)

private def words28 : Fin 2 → ℕ :=
  ![0x358d5,
    0x358d5]

private def factor28 (u v : ℕ) : ℕ :=
  digit (words28 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts28 (u v : ℕ) : Prop :=
  RowCheck (row (factor28 u v)) (1225 + 55440 * u) (8400 + 55440 * v) 110880

private theorem check28 : ∀ (u v : Fin 2), accepts28 u.val v.val := by decide

theorem cell28 : Cell A m 1225 8400 55440 := by
  apply split_cell (A := A) (m := m) (k := 1225) (l := 8400) (H := 55440) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check28 u v)

private def words29 : Fin 3 → ℕ :=
  ![0xd836427,
    0x2735cd8,
    0xd709cd9]

private def factor29 (u v : ℕ) : ℕ :=
  digit (words29 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts29 (u v : ℕ) : Prop :=
  RowCheck (row (factor29 u v)) (1225 + 55440 * u) (43680 + 55440 * v) 166320

private theorem check29 : ∀ (u v : Fin 3), accepts29 u.val v.val := by decide

theorem cell29 : Cell A m 1225 43680 55440 := by
  apply split_cell (A := A) (m := m) (k := 1225) (l := 43680) (H := 55440) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check29 u v)

private def words30 : Fin 3 → ℕ :=
  ![0x2736cda,
    0xda09cdb,
    0xdb36827]

private def factor30 (u v : ℕ) : ℕ :=
  digit (words30 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts30 (u v : ℕ) : Prop :=
  RowCheck (row (factor30 u v)) (6265 + 55440 * u) (48720 + 55440 * v) 166320

private theorem check30 : ∀ (u v : Fin 3), accepts30 u.val v.val := by decide

theorem cell30 : Cell A m 6265 48720 55440 := by
  apply split_cell (A := A) (m := m) (k := 6265) (l := 48720) (H := 55440) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check30 u v)

private def words31 : Fin 5 → ℕ :=
  ![0xdc0f4de3802f,
    0xde3743d3802f,
    0xdf37cdf0f42f,
    0xdd378dc3802f,
    0x3d370dd3802f]

private def factor31 (u v : ℕ) : ℕ :=
  digit (words31 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts31 (u v : ℕ) : Prop :=
  RowCheck (row (factor31 u v)) (11305 + 55440 * u) (13440 + 55440 * v) 277200

private theorem check31 : ∀ (u v : Fin 5), accepts31 u.val v.val := by decide

theorem cell31 : Cell A m 11305 13440 55440 := by
  apply split_cell (A := A) (m := m) (k := 11305) (l := 13440) (H := 55440) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check31 u v)

private def words32 : Fin 8 → ℕ :=
  ![0x384e3390e2384e6390e2,
    0x394e4394e1394e4394e1,
    0x390e6384e2390e3384e2,
    0x394e1394e2394e1394e2,
    0x384e3390e2384e6390e2,
    0x394e4394e1394e4394e1,
    0x390e6384e2390e3384e2,
    0x394e1394e2394e1394e2]

private def factor32 (u v : ℕ) : ℕ :=
  digit (words32 ⟨u % 8, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts32 (u v : ℕ) : Prop :=
  RowCheck (row (factor32 u v)) (21385 + 55440 * u) (53760 + 55440 * v) 443520

private theorem check32 : ∀ (u v : Fin 8), accepts32 u.val v.val := by decide

theorem cell32 : Cell A m 21385 53760 55440 := by
  apply split_cell (A := A) (m := m) (k := 21385) (l := 53760) (H := 55440) (n := 8) (by decide)
  intro u v
  exact row_cell (row_valid _) (check32 u v)

private def words33 : Fin 9 → ℕ :=
  ![0xee3a8273b8ea09cee3a827,
    0x273a8ec09cea3b02739cec,
    0xe809cec39c273b0ed09cec,
    0xe93a8273a4ea09ce93a827,
    0x273a8ec09ce73b0273a8ec,
    0xe709cec3b4273b0e809cec,
    0xeb3a4273ace909ceb3a427,
    0x2739cec09cea3b0273a8ec,
    0xed09cec3a0273b0e709cec]

private def factor33 (u v : ℕ) : ℕ :=
  digit (words33 ⟨u % 9, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts33 (u v : ℕ) : Prop :=
  RowCheck (row (factor33 u v)) (36505 + 55440 * u) (38640 + 55440 * v) 498960

private theorem check33 : ∀ (u v : Fin 9), accepts33 u.val v.val := by decide

theorem cell33 : Cell A m 36505 38640 55440 := by
  apply split_cell (A := A) (m := m) (k := 36505) (l := 38640) (H := 55440) (n := 9) (by decide)
  intro u v
  exact row_cell (row_valid _) (check33 u v)

private def words34 : Fin 11 → ℕ :=
  ![0xfd3dcf83c8f33fcef3f0f43c0f1,
    0xf93e4f13e4f53c0f93e4f23dcef,
    0xf53c0f23bcfb3c4f7400fd40cff,
    0xfb3f4f83dd033ccfa3bcf0400f4,
    0xef3c8f83d4f03f4fa3d0fc3cd03,
    0xf03fcf33c4ef40cf2408f73f4f5,
    0xf23d0f83f1003dcf13c0ef3fcfb,
    0xfe3bcf53c0fe3c8fa3f8fe3c4f3,
    0xf63c4f63ccf63bcf43d8f63d4f0,
    0xff3f0f83d0f13d4f03cd013bd00,
    0xf33d4ef404f73ecfa3c4ff3c902]

private def factor34 (u v : ℕ) : ℕ :=
  digit (words34 ⟨u % 11, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts34 (u v : ℕ) : Prop :=
  RowCheck (row (factor34 u v)) (41545 + 55440 * u) (33600 + 55440 * v) 609840

private theorem check34 : ∀ (u v : Fin 11), accepts34 u.val v.val := by decide

theorem cell34 : Cell A m 41545 33600 55440 := by
  apply split_cell (A := A) (m := m) (k := 41545) (l := 33600) (H := 55440) (n := 11) (by decide)
  intro u v
  exact row_cell (row_valid _) (check34 u v)

private def words35 : Fin 11 → ℕ :=
  ![0x4514c001003e11c490fc5100041,
    0x3e0004a11c4e1204112c400fc42,
    0x3f110401184b138490f80011442,
    0x4a1203f0f853144491004510442,
    0x100461103f104491144712c3e,
    0x5210452144441483e1184812842,
    0x401183e12c471104814c3f13842,
    0x4b144470004110044128530f83f,
    0x410fc48114000f8491104b14c40,
    0x480f8450fc40118491044411c42,
    0x531144b1044a0fc4911c3e10042]

private def factor35 (u v : ℕ) : ℕ :=
  digit (words35 ⟨u % 11, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts35 (u v : ℕ) : Prop :=
  RowCheck (row (factor35 u v)) (1225 + 5040 * u) (3360 + 5040 * v) 55440 ∨
  (u = 0 ∧ v = 1) ∨
  (u = 0 ∧ v = 8) ∨
  (u = 1 ∧ v = 9) ∨
  (u = 2 ∧ v = 2) ∨
  (u = 4 ∧ v = 10) ∨
  (u = 7 ∧ v = 7) ∨
  (u = 8 ∧ v = 6)

private theorem check35 : ∀ (u v : Fin 11), accepts35 u.val v.val := by decide

theorem cell35 : Cell A m 1225 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1225) (l := 3360) (H := 5040) (n := 11) (by decide)
  intro u v
  rcases check35 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩ | ⟨hu4, hv4⟩ | ⟨hu5, hv5⟩ | ⟨hu6, hv6⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell28
  · rw [hu1, hv1]
    exact cell29
  · rw [hu2, hv2]
    exact cell30
  · rw [hu3, hv3]
    exact cell31
  · rw [hu4, hv4]
    exact cell32
  · rw [hu5, hv5]
    exact cell33
  · rw [hu6, hv6]
    exact cell34

private def words36 : Fin 4 → ℕ :=
  ![0xa4290a429,
    0xb02d0ac2a,
    0xa4290a429,
    0xb02d0ac2a]

private def factor36 (u v : ℕ) : ℕ :=
  digit (words36 ⟨u % 4, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts36 (u v : ℕ) : Prop :=
  RowCheck (row (factor36 u v)) (1351 + 5040 * u) (3360 + 5040 * v) 20160

private theorem check36 : ∀ (u v : Fin 4), accepts36 u.val v.val := by decide

theorem cell36 : Cell A m 1351 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1351) (l := 3360) (H := 5040) (n := 4) (by decide)
  intro u v
  exact row_cell (row_valid _) (check36 u v)

private def words37 : Fin 2 → ℕ :=
  ![0x2acaa,
    0x2acaa]

private def factor37 (u v : ℕ) : ℕ :=
  digit (words37 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts37 (u v : ℕ) : Prop :=
  RowCheck (row (factor37 u v)) (1363 + 35280 * u) (33600 + 35280 * v) 70560

private theorem check37 : ∀ (u v : Fin 2), accepts37 u.val v.val := by decide

theorem cell37 : Cell A m 1363 33600 35280 := by
  apply split_cell (A := A) (m := m) (k := 1363) (l := 33600) (H := 35280) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check37 u v)

private def words38 : Fin 3 → ℕ :=
  ![0xae2b41f,
    0xae2b41f,
    0xae2b41f]

private def factor38 (u v : ℕ) : ℕ :=
  digit (words38 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts38 (u v : ℕ) : Prop :=
  RowCheck (row (factor38 u v)) (16483 + 35280 * u) (28560 + 35280 * v) 105840

private theorem check38 : ∀ (u v : Fin 3), accepts38 u.val v.val := by decide

theorem cell38 : Cell A m 16483 28560 35280 := by
  apply split_cell (A := A) (m := m) (k := 16483) (l := 28560) (H := 35280) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check38 u v)

private def words39 : Fin 3 → ℕ :=
  ![0xc907cc9,
    0xcb07ccc,
    0xca07cca]

private def factor39 (u v : ℕ) : ℕ :=
  digit (words39 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts39 (u v : ℕ) : Prop :=
  RowCheck (row (factor39 u v)) (21523 + 35280 * u) (8400 + 35280 * v) 105840

private theorem check39 : ∀ (u v : Fin 3), accepts39 u.val v.val := by decide

theorem cell39 : Cell A m 21523 8400 35280 := by
  apply split_cell (A := A) (m := m) (k := 21523) (l := 8400) (H := 35280) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check39 u v)

private def words40 : Fin 10 → ℕ :=
  ![0x334ce3382f338ce338ce0bcce,
    0x348d13342f33cd2344d00bccf,
    0x338ce3382f334ce338ce0bcce,
    0x33cd03482f344cf334d20bcd1,
    0xec3b0ec2f0ec3b0ec3b0bc3b,
    0x334cf3442f348d033cd10bcd2,
    0x338ce3342f338ce338ce0bcce,
    0x344d233c2f334d1348cf0bcd0,
    0x338ce3382f338ce334ce0bcce,
    0xec3b0ec2f0ec3b0ec3b0bc3b]

private def factor40 (u v : ℕ) : ℕ :=
  digit (words40 ⟨u % 10, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts40 (u v : ℕ) : Prop :=
  RowCheck (row (factor40 u v)) (26563 + 35280 * u) (8400 + 35280 * v) 352800

private theorem check40 : ∀ (u v : Fin 10), accepts40 u.val v.val := by decide

theorem cell40 : Cell A m 26563 8400 35280 := by
  apply split_cell (A := A) (m := m) (k := 26563) (l := 8400) (H := 35280) (n := 10) (by decide)
  intro u v
  exact row_cell (row_valid _) (check40 u v)

private def words41 : Fin 7 → ℕ :=
  ![0x214832248622082,
    0x84210842108420884,
    0x8520c8722c8222c86,
    0x86000892088322887,
    0x832188221c8900085,
    0x872088520c8800089,
    0x822208a2188721483]

private def factor41 (u v : ℕ) : ℕ :=
  digit (words41 ⟨u % 7, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts41 (u v : ℕ) : Prop :=
  RowCheck (row (factor41 u v)) (1363 + 5040 * u) (3360 + 5040 * v) 35280 ∨
  (u = 0 ∧ v = 6) ∨
  (u = 3 ∧ v = 5) ∨
  (u = 4 ∧ v = 1) ∨
  (u = 5 ∧ v = 1)

private theorem check41 : ∀ (u v : Fin 7), accepts41 u.val v.val := by decide

theorem cell41 : Cell A m 1363 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1363) (l := 3360) (H := 5040) (n := 7) (by decide)
  intro u v
  rcases check41 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell37
  · rw [hu1, hv1]
    exact cell38
  · rw [hu2, hv2]
    exact cell39
  · rw [hu3, hv3]
    exact cell40

private def words42 : Fin 5 → ℕ :=
  ![0x2f0d43c0c031,
    0x2f0f0310d430,
    0x2f0e0380e038,
    0x2f0c0350c43c,
    0x2f0c4300f035]

private def factor42 (u v : ℕ) : ℕ :=
  digit (words42 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts42 (u v : ℕ) : Prop :=
  RowCheck (row (factor42 u v)) (1531 + 5040 * u) (3360 + 5040 * v) 25200

private theorem check42 : ∀ (u v : Fin 5), accepts42 u.val v.val := by decide

theorem cell42 : Cell A m 1531 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1531) (l := 3360) (H := 5040) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check42 u v)

private def words43 : Fin 3 → ℕ :=
  ![0x1f0a023,
    0x1f08c28,
    0x1f08020]

private def factor43 (u v : ℕ) : ℕ :=
  digit (words43 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts43 (u v : ℕ) : Prop :=
  RowCheck (row (factor43 u v)) (1651 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check43 : ∀ (u v : Fin 3), accepts43 u.val v.val := by decide

theorem cell43 : Cell A m 1651 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1651) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check43 u v)

private def words44 : Fin 3 → ℕ :=
  ![0x2207c24,
    0x2107c26,
    0x2207c21]

private def factor44 (u v : ℕ) : ℕ :=
  digit (words44 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts44 (u v : ℕ) : Prop :=
  RowCheck (row (factor44 u v)) (1783 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check44 : ∀ (u v : Fin 3), accepts44 u.val v.val := by decide

theorem cell44 : Cell A m 1783 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1783) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check44 u v)

private def words45 : Fin 13 → ℕ :=
  ![0x681845716c6016866194581645618c62,
    0x661b059180671a8571585d16c5817863,
    0x631ac5b1b4561885e190591945717458,
    0x5c1585c1705c1705c1705b1685c1705c,
    0x6016c631605d15c5a164661786415867,
    0x59188661685e1606716c5615c611b860,
    0x5717c5f17c5f158591605f17c5d17c5e,
    0x5d194561985718c5b178641605a18459,
    0x6919c5e1746d16463168571806216056,
    0x581a46d1945a16c5d18c601585e16457,
    0x6d1685815c5917856180631746a16c68,
    0x5e1906b158581946015c6818c591685d,
    0x561a85d16468180581845a1885b15c66]

private def factor45 (u v : ℕ) : ℕ :=
  digit (words45 ⟨u % 13, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts45 (u v : ℕ) : Prop :=
  RowCheck (row (factor45 u v)) (1855 + 5040 * u) (3360 + 5040 * v) 65520

private theorem check45 : ∀ (u v : Fin 13), accepts45 u.val v.val := by decide

theorem cell45 : Cell A m 1855 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 1855) (l := 3360) (H := 5040) (n := 13) (by decide)
  intro u v
  exact row_cell (row_valid _) (check45 u v)

private def words46 : Fin 3 → ℕ :=
  ![0x1f08823,
    0x1f08828,
    0x1f08020]

private def factor46 (u v : ℕ) : ℕ :=
  digit (words46 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts46 (u v : ℕ) : Prop :=
  RowCheck (row (factor46 u v)) (2191 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check46 : ∀ (u v : Fin 3), accepts46 u.val v.val := by decide

theorem cell46 : Cell A m 2191 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 2191) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check46 u v)

private def words47 : Fin 3 → ℕ :=
  ![0x1f08c28,
    0x1f08020,
    0x1f0a023]

private def factor47 (u v : ℕ) : ℕ :=
  digit (words47 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts47 (u v : ℕ) : Prop :=
  RowCheck (row (factor47 u v)) (2371 + 5040 * u) (3360 + 5040 * v) 15120

private theorem check47 : ∀ (u v : Fin 3), accepts47 u.val v.val := by decide

theorem cell47 : Cell A m 2371 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 2371) (l := 3360) (H := 5040) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check47 u v)

private def words48 : Fin 11 → ℕ :=
  ![0x4a1203f0f850144491004510442,
    0x55100461103f104491144712c3e,
    0x5210452144441483e1184812842,
    0x401183e12c471104814c3f13842,
    0x4b144471404110044128530f83f,
    0x410fc481144d0f8491104b14c40,
    0x480f8450fc40118491044411c42,
    0x4d1144b1044a0fc4911c3e10042,
    0x4514c501003e11c490fc5113441,
    0x3e1544a11c4e1204112c400fc42,
    0x3f110401184b134490f85511442]

private def factor48 (u v : ℕ) : ℕ :=
  digit (words48 ⟨u % 11, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts48 (u v : ℕ) : Prop :=
  RowCheck (row (factor48 u v)) (2485 + 5040 * u) (3360 + 5040 * v) 55440

private theorem check48 : ∀ (u v : Fin 11), accepts48 u.val v.val := by decide

theorem cell48 : Cell A m 2485 3360 5040 := by
  apply split_cell (A := A) (m := m) (k := 2485) (l := 3360) (H := 5040) (n := 11) (by decide)
  intro u v
  exact row_cell (row_valid _) (check48 u v)

private def words49 : Fin 2 → ℕ :=
  ![0x709c1,
    0x709c1]

private def factor49 (u v : ℕ) : ℕ :=
  digit (words49 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts49 (u v : ℕ) : Prop :=
  RowCheck (row (factor49 u v)) (2623 + 287280 * u) (245280 + 287280 * v) 574560

private theorem check49 : ∀ (u v : Fin 2), accepts49 u.val v.val := by decide

theorem cell49 : Cell A m 2623 245280 287280 := by
  apply split_cell (A := A) (m := m) (k := 2623) (l := 245280) (H := 287280) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check49 u v)

private def words50 : Fin 2 → ℕ :=
  ![0x711c3,
    0x70dc4]

private def factor50 (u v : ℕ) : ℕ :=
  digit (words50 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts50 (u v : ℕ) : Prop :=
  RowCheck (row (factor50 u v)) (47983 + 287280 * u) (94080 + 287280 * v) 574560

private theorem check50 : ∀ (u v : Fin 2), accepts50 u.val v.val := by decide

theorem cell50 : Cell A m 47983 94080 287280 := by
  apply split_cell (A := A) (m := m) (k := 47983) (l := 94080) (H := 287280) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check50 u v)

private def words51 : Fin 2 → ℕ :=
  ![0x719c5,
    0x719c5]

private def factor51 (u v : ℕ) : ℕ :=
  digit (words51 ⟨u % 2, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts51 (u v : ℕ) : Prop :=
  RowCheck (row (factor51 u v)) (78223 + 287280 * u) (154560 + 287280 * v) 574560

private theorem check51 : ∀ (u v : Fin 2), accepts51 u.val v.val := by decide

theorem cell51 : Cell A m 78223 154560 287280 := by
  apply split_cell (A := A) (m := m) (k := 78223) (l := 154560) (H := 287280) (n := 2) (by decide)
  intro u v
  exact row_cell (row_valid _) (check51 u v)

private def words52 : Fin 3 → ℕ :=
  ![0x11f71dc7,
    0x11f721c8,
    0x11f725c9]

private def factor52 (u v : ℕ) : ℕ :=
  digit (words52 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts52 (u v : ℕ) : Prop :=
  RowCheck (row (factor52 u v)) (78223 + 287280 * u) (169680 + 287280 * v) 861840

private theorem check52 : ∀ (u v : Fin 3), accepts52 u.val v.val := by decide

theorem cell52 : Cell A m 78223 169680 287280 := by
  apply split_cell (A := A) (m := m) (k := 78223) (l := 169680) (H := 287280) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check52 u v)

private def words53 : Fin 5 → ℕ :=
  ![0x2f729ca729ca,
    0x2f72dcb72dcb,
    0x2f731cc731cc,
    0x2f735cd735cd,
    0x2f739ce739ce]

private def factor53 (u v : ℕ) : ℕ :=
  digit (words53 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts53 (u v : ℕ) : Prop :=
  RowCheck (row (factor53 u v)) (138703 + 287280 * u) (3360 + 287280 * v) 1436400

private theorem check53 : ∀ (u v : Fin 5), accepts53 u.val v.val := by decide

theorem cell53 : Cell A m 138703 3360 287280 := by
  apply split_cell (A := A) (m := m) (k := 138703) (l := 3360) (H := 287280) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check53 u v)

private def words54 : Fin 5 → ℕ :=
  ![0x2f73dcf73dcf,
    0x2f745d2741d4,
    0x2f74dd0745d4,
    0x2f741d3749d4,
    0x2f749d174dd4]

private def factor54 (u v : ℕ) : ℕ :=
  digit (words54 ⟨u % 5, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts54 (u v : ℕ) : Prop :=
  RowCheck (row (factor54 u v)) (138703 + 287280 * u) (78960 + 287280 * v) 1436400

private theorem check54 : ∀ (u v : Fin 5), accepts54 u.val v.val := by decide

theorem cell54 : Cell A m 138703 78960 287280 := by
  apply split_cell (A := A) (m := m) (k := 138703) (l := 78960) (H := 287280) (n := 5) (by decide)
  intro u v
  exact row_cell (row_valid _) (check54 u v)

private def words55 : Fin 7 → ℕ :=
  ![0x8221c893308520c86,
    0x8520dd77688921c82,
    0x1da218872148320889,
    0x83224867588233085,
    0x84210842088421084,
    0x87758827648621483,
    0x892088375c87219dc]

private def factor55 (u v : ℕ) : ℕ :=
  digit (words55 ⟨u % 7, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts55 (u v : ℕ) : Prop :=
  RowCheck (row (factor55 u v)) (153823 + 287280 * u) (63840 + 287280 * v) 2010960

private theorem check55 : ∀ (u v : Fin 7), accepts55 u.val v.val := by decide

theorem cell55 : Cell A m 153823 63840 287280 := by
  apply split_cell (A := A) (m := m) (k := 153823) (l := 63840) (H := 287280) (n := 7) (by decide)
  intro u v
  exact row_cell (row_valid _) (check55 u v)

private def words56 : Fin 3 → ℕ :=
  ![0x1de7751f,
    0x1dd7791f,
    0x1c97251f]

private def factor56 (u v : ℕ) : ℕ :=
  digit (words56 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts56 (u v : ℕ) : Prop :=
  RowCheck (row (factor56 u v)) (168943 + 287280 * u) (154560 + 287280 * v) 861840

private theorem check56 : ∀ (u v : Fin 3), accepts56 u.val v.val := by decide

theorem cell56 : Cell A m 168943 154560 287280 := by
  apply split_cell (A := A) (m := m) (k := 168943) (l := 154560) (H := 287280) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check56 u v)

private def words57 : Fin 3 → ℕ :=
  ![0x1df7811f,
    0x1df7811f,
    0x1df7811f]

private def factor57 (u v : ℕ) : ℕ :=
  digit (words57 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts57 (u v : ℕ) : Prop :=
  RowCheck (row (factor57 u v)) (229423 + 287280 * u) (63840 + 287280 * v) 861840

private theorem check57 : ∀ (u v : Fin 3), accepts57 u.val v.val := by decide

theorem cell57 : Cell A m 229423 63840 287280 := by
  apply split_cell (A := A) (m := m) (k := 229423) (l := 63840) (H := 287280) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check57 u v)

private def words58 : Fin 4 → ℕ :=
  ![0x795e1799e1,
    0x789e2789e2,
    0x785e3785e4,
    0x791e3795e6]

private def factor58 (u v : ℕ) : ℕ :=
  digit (words58 ⟨u % 4, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts58 (u v : ℕ) : Prop :=
  RowCheck (row (factor58 u v)) (229423 + 287280 * u) (169680 + 287280 * v) 1149120

private theorem check58 : ∀ (u v : Fin 4), accepts58 u.val v.val := by decide

theorem cell58 : Cell A m 229423 169680 287280 := by
  apply split_cell (A := A) (m := m) (k := 229423) (l := 169680) (H := 287280) (n := 4) (by decide)
  intro u v
  exact row_cell (row_valid _) (check58 u v)

private def words59 : Fin 7 → ℕ :=
  ![0x82210842108421084,
    0x1e82188520c877a482,
    0x1eb21c867ac8920883,
    0xcc214832188221c89,
    0x1e9224872088520dea,
    0x8520c82225e821887,
    0x1e7208cc2148322486]

private def factor59 (u v : ℕ) : ℕ :=
  digit (words59 ⟨u % 7, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts59 (u v : ℕ) : Prop :=
  RowCheck (row (factor59 u v)) (244543 + 287280 * u) (48720 + 287280 * v) 2010960

private theorem check59 : ∀ (u v : Fin 7), accepts59 u.val v.val := by decide

theorem cell59 : Cell A m 244543 48720 287280 := by
  apply split_cell (A := A) (m := m) (k := 244543) (l := 48720) (H := 287280) (n := 7) (by decide)
  intro u v
  exact row_cell (row_valid _) (check59 u v)

private def words60 : Fin 11 → ℕ :=
  ![0x1fc7b9ec7bc3e7edfa7e43f7b440,
    0x3e7bdf97c8407b0437d1f67b43f,
    0x1fb0fdf67c9fa7cdee0f843101ef,
    0x1ec7cdf40f9f77d5f07d9ef7b443,
    0x1ee10dfa7b1f00fdef7c4407b43e,
    0x1f17e84010def7dc3e0fdee7b5f8,
    0x1f07d43e7c9f110dfc101f80fdf9,
    0x3f101ee7c9fb7d9f710df10f9fa,
    0x1f97c43f7c9ec0f8407c1fc10dee,
    0x400f9f87c83f7c1f97b1f57b5f3,
    0x1f87d0437c1ee1003f7e83e7b5ec]

private def factor60 (u v : ℕ) : ℕ :=
  digit (words60 ⟨u % 11, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts60 (u v : ℕ) : Prop :=
  RowCheck (row (factor60 u v)) (244543 + 287280 * u) (230160 + 287280 * v) 3160080

private theorem check60 : ∀ (u v : Fin 11), accepts60 u.val v.val := by decide

theorem cell60 : Cell A m 244543 230160 287280 := by
  apply split_cell (A := A) (m := m) (k := 244543) (l := 230160) (H := 287280) (n := 11) (by decide)
  intro u v
  exact row_cell (row_valid _) (check60 u v)

private def words61 : Fin 8 → ℕ :=
  ![0x78473785c4785c4785c4,
    0x711fd711fd711fd71073,
    0x80dc47f9c480c737f9c4,
    0x711e271073711e2711e2,
    0x78473785c4785c4785c4,
    0x7120071201711ff71073,
    0x7f9c4809c47f8737fdc4,
    0x711e271073711e2711e2]

private def factor61 (u v : ℕ) : ℕ :=
  digit (words61 ⟨u % 8, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts61 (u v : ℕ) : Prop :=
  RowCheck (row (factor61 u v)) (259663 + 287280 * u) (48720 + 287280 * v) 2298240

private theorem check61 : ∀ (u v : Fin 8), accepts61 u.val v.val := by decide

theorem cell61 : Cell A m 259663 48720 287280 := by
  apply split_cell (A := A) (m := m) (k := 259663) (l := 48720) (H := 287280) (n := 8) (by decide)
  intro u v
  exact row_cell (row_valid _) (check61 u v)

private def words62 : Fin 13 → ℕ :=
  ![0x611905a158658360719e051660f81857,
    0x5619c5915e0c19610186151920b8105a,
    0x20b18615858641a86515c591685681a0f,
    0x205164678120884c5a158618321115c64,
    0x21083c5716856832051646519e0a81a04,
    0x591586419e118585782204186151aa05,
    0x6a8460818604814598360981c5715a0b,
    0x20415c6a81c671920c168568506119459,
    0x6484a0c8485a15a1282a118120719c65,
    0x651685682a0719c6a8386415e0516614,
    0x571960919059186158306a85e1316856,
    0x20d82c658205781c678245a1585919061,
    0x6783a051660a1685685457836108186a]

private def factor62 (u v : ℕ) : ℕ :=
  digit (words62 ⟨u % 13, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts62 (u v : ℕ) : Prop :=
  RowCheck (row (factor62 u v)) (259663 + 287280 * u) (275520 + 287280 * v) 3734640

private theorem check62 : ∀ (u v : Fin 13), accepts62 u.val v.val := by decide

theorem cell62 : Cell A m 259663 275520 287280 := by
  apply split_cell (A := A) (m := m) (k := 259663) (l := 275520) (H := 287280) (n := 13) (by decide)
  intro u v
  exact row_cell (row_valid _) (check62 u v)

private def words63 : Fin 17 → ℕ :=
  ![0x9825c9386c8f2349e26c942748c2422189e202c892,
    0x2272888f2521a24a1c8a49024e242788c26c912349d,
    0x8f8789b28a272409d2448d2c89724a1d2608c25093,
    0x912349086c9e288938a49b860942621c2762023c8c,
    0x22123097276232509228a22260912362723c9b2c490,
    0x94866192308d86619262192889d23c922409e25e19,
    0x9d2489e2c61c2321f87e1f23c9025c942448d87e1f,
    0x932689a2609a268912309a2689a2689a2689a2689a,
    0x8d2609425c9023e2b24cb12321c8749e2489d28891,
    0x9e2409223c9d2ca2488a1d2448d232268709389c97,
    0x21823c912349327a268a4922521e27497230982409b,
    0x2262761c86c9426e182c4978789e24c90234922308f,
    0x8c24e25248972448d8a49d2409826e182c88f27894,
    0x978608c27a248989087893248b22508f876202448d,
    0x22889e282408c274942c8912348f8722425e2024a26,
    0x902448d86c9224c8c8748f25e268a89b27a1c86a22,
    0x21a26c9886e1d25c8f8a48c888922448d2509088625]

private def factor63 (u v : ℕ) : ℕ :=
  digit (words63 ⟨u % 17, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts63 (u v : ℕ) : Prop :=
  RowCheck (row (factor63 u v)) (274783 + 287280 * u) (109200 + 287280 * v) 4883760

private theorem check63 : ∀ (u v : Fin 17), accepts63 u.val v.val := by decide

theorem cell63 : Cell A m 274783 109200 287280 := by
  apply split_cell (A := A) (m := m) (k := 274783) (l := 109200) (H := 287280) (n := 17) (by decide)
  intro u v
  exact row_cell (row_valid _) (check63 u v)

private def words64 : Fin 23 → ℕ :=
  ![0x25b8de3d8be3c8fe588e2408b2308ea2e93e5d8d64b8b6458ce4294e44,
    0x257922398d63c96a528f6368ba3e8ea2c8be4f9423394e418b6308c632,
    0x22f9263897a3c94a2e8c2399763e8ea328ce358b231952379564b8b64a,
    0x22d906328ba3c91a3b8d2429262f8c65c92a398de438c22c9025e94245,
    0x22e92e2d90e308ee318ce4595a3e8ea378d65e8ca348fe5595e2f8b23d,
    0x2428b2348e62d8ca388be478de3e8ea4c90e309225b9164a9122e93a56,
    0x23f8c2468ee2c92e2d9024e8e6368d235972598e25a8ba328c6519625d,
    0x2358e23b8de2f956518b22d96a3e8c2459062e8da5391e4997a348ce48,
    0x2378ee5a9263c93a34952448c62c8ba539422f94641976338f6368c240,
    0x23b8be3691e3192a4890a2e8fe3e8ca2d8b25c8ce50962408e23794a35,
    0x24f8ca4e90a3c8ba3d8da5896e358be3392e2d9562c8de3091e5291a31,
    0x25393e2e9563c8c259936568ce348ea36922328fe2d8c65e8b2448be42,
    0x2389124f93632906339762f8d63e8de31962438c23d8da2d8d23b95a2c,
    0x25c90e2c8ce3c8d25e8c6378e23e8ea5996a4292a5d8ca2f8ba2d8f636,
    0x2338fe318f6368b2458ca359123e8e630956349662e91a3893a549022d,
    0x2348b6379523893e4291e2c8da3e8ea578ba418be468e6598d63190e30,
    0x2399162f8b63c9324f8d6438c22e8b2558e2368c63b8ce519225d92637,
    0x2329664a93a3c8b6398ba5a902318ea2f94a2c8ee47942348c24190a38,
    0x23d8da449222e8c6308b63891e3e8ce398ca3b976378b253916509522f,
    0x2318ba478ca3c8f63692a338b63e8ea468d25390e308d6399622c93649,
    0x22c8e6438c23c8ce419265190a378b63b95e4593232936318be408ba34,
    0x245962338b23c90a2f8de349063e8ea388b6448f6359462e9764e9563f,
    0x23090a3f92a359762c93a319163b8ea408e64b8b62f8d2448ca3d8da33]

private def factor64 (u v : ℕ) : ℕ :=
  digit (words64 ⟨u % 23, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts64 (u v : ℕ) : Prop :=
  RowCheck (row (factor64 u v)) (274783 + 287280 * u) (124320 + 287280 * v) 6607440

private theorem check64 : ∀ (u v : Fin 23), accepts64 u.val v.val := by decide

theorem cell64 : Cell A m 274783 124320 287280 := by
  apply split_cell (A := A) (m := m) (k := 274783) (l := 124320) (H := 287280) (n := 23) (by decide)
  intro u v
  exact row_cell (row_valid _) (check64 u v)

private def words65 : Fin 19 → ℕ :=
  ![0x1a3688006e9a9699b16bdac6a9bf6b5a56c1ae69db96ada4,
    0x1a26d1ad6d1b46bdb46ada56c1b4691a96a9b468db16a1ac,
    0x1bd69dae6a1a46c1a66c5b56b1b368dad6f1c06e5ab6a9a2,
    0x1a56bdaa6b5bf6c9ab68da86a5bb6cc0069dba6b9a4689bc,
    0x1b8701bf68dbc6e9a7699b1691ac6d9b36a1b9695a26a5af,
    0x1bf6b1a46b9ad6ada9000006f1aa695b06cdbe689af699a3,
    0x1b76ddb76dda86ddb7695a66c5b769db76dda26ddae6ddb7,
    0x1b16edac695a76b5b6691bd6a1a36e1af689b56cdba6c9a6,
    0x1a46c9b86a9ae6f1a36e9be699af6a5a26ada86b5a76d9a5,
    0x1a66c5a36adb26d5ad6a9af69dbc689a4001a56c1c06b800,
    0x1c06d9a76e1be691af6c9a96f5a26a9ab6b0006f1ad68db3,
    0x1b3699ab6f5ac6b9a56b400689a86edb668da76a9a9691ba,
    0x1aa6cda56c1b66a5bc69da268da4699b16c9ac6a1bd6b5ae,
    0x1a76a1a6691aa68db5689ad701bd6f1ae6a5b86d9b2695b0,
    0x1b268da96cdbd6e1a26d9aa6e5ab6d5a6695b0691bc6bdad,
    0x1ab6e9bb699b1689ac001a4695a96a1aa6f8006bda36f5b6,
    0x1ad691b5001a2695b06f1b96adb66e9a3699b1001a869da9,
    0x695a8689a66c5b36a5a36c9a76bdbc691bf001b86e5ab,
    0x1bb6b5a269da36a9a46a1ab6bc00001b26d9a66a5a56b1bd]

private def factor65 (u v : ℕ) : ℕ :=
  digit (words65 ⟨u % 19, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts65 (u v : ℕ) : Prop :=
  RowCheck (row (factor65 u v)) (2623 + 15120 * u) (3360 + 15120 * v) 287280 ∨
  (u = 0 ∧ v = 16) ∨
  (u = 3 ∧ v = 6) ∨
  (u = 5 ∧ v = 10) ∨
  (u = 5 ∧ v = 11) ∨
  (u = 9 ∧ v = 0) ∨
  (u = 9 ∧ v = 5) ∨
  (u = 10 ∧ v = 4) ∨
  (u = 11 ∧ v = 10) ∨
  (u = 15 ∧ v = 4) ∨
  (u = 15 ∧ v = 11) ∨
  (u = 16 ∧ v = 3) ∨
  (u = 16 ∧ v = 15) ∨
  (u = 17 ∧ v = 3) ∨
  (u = 17 ∧ v = 18) ∨
  (u = 18 ∧ v = 7) ∨
  (u = 18 ∧ v = 8)

private theorem check65 : ∀ (u v : Fin 19), accepts65 u.val v.val := by decide

theorem cell65 : Cell A m 2623 3360 15120 := by
  apply split_cell (A := A) (m := m) (k := 2623) (l := 3360) (H := 15120) (n := 19) (by decide)
  intro u v
  rcases check65 u v with h | ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩ | ⟨hu4, hv4⟩ | ⟨hu5, hv5⟩ | ⟨hu6, hv6⟩ | ⟨hu7, hv7⟩ | ⟨hu8, hv8⟩ | ⟨hu9, hv9⟩ | ⟨hu10, hv10⟩ | ⟨hu11, hv11⟩ | ⟨hu12, hv12⟩ | ⟨hu13, hv13⟩ | ⟨hu14, hv14⟩ | ⟨hu15, hv15⟩
  · exact row_cell (row_valid _) h
  · rw [hu0, hv0]
    exact cell49
  · rw [hu1, hv1]
    exact cell50
  · rw [hu2, hv2]
    exact cell51
  · rw [hu3, hv3]
    exact cell52
  · rw [hu4, hv4]
    exact cell53
  · rw [hu5, hv5]
    exact cell54
  · rw [hu6, hv6]
    exact cell55
  · rw [hu7, hv7]
    exact cell56
  · rw [hu8, hv8]
    exact cell57
  · rw [hu9, hv9]
    exact cell58
  · rw [hu10, hv10]
    exact cell59
  · rw [hu11, hv11]
    exact cell60
  · rw [hu12, hv12]
    exact cell61
  · rw [hu13, hv13]
    exact cell62
  · rw [hu14, hv14]
    exact cell63
  · rw [hu15, hv15]
    exact cell64

private def words66 : Fin 9 → ℕ :=
  ![0x10b4810c42d254310b4910c,
    0x10c42d204310b4890c42d25,
    0x11f4310b47d0c42d1f4310b,
    0x10b48d0c42d204310b4950c,
    0x10c42d254310b4810c42d22,
    0x11f4310b47d0c42d1f4310b,
    0x10b4850c42d214310b4810c,
    0x10c42d224310b4950c42d20,
    0x11f4310b47d0c42d1f4310b]

private def factor66 (u v : ℕ) : ℕ :=
  digit (words66 ⟨u % 9, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts66 (u v : ℕ) : Prop :=
  RowCheck (row (factor66 u v)) (7663 + 15120 * u) (3360 + 15120 * v) 136080

private theorem check66 : ∀ (u v : Fin 9), accepts66 u.val v.val := by decide

theorem cell66 : Cell A m 7663 3360 15120 := by
  apply split_cell (A := A) (m := m) (k := 7663) (l := 3360) (H := 15120) (n := 9) (by decide)
  intro u v
  exact row_cell (row_valid _) (check66 u v)

private def words67 : Fin 3 → ℕ :=
  ![0x11547d0f,
    0x11543d1c,
    0x10f47d1c]

private def factor67 (u v : ℕ) : ℕ :=
  digit (words67 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts67 (u v : ℕ) : Prop :=
  RowCheck (row (factor67 u v)) (27823 + 105840 * u) (33600 + 105840 * v) 317520

private theorem check67 : ∀ (u v : Fin 3), accepts67 u.val v.val := by decide

theorem cell67 : Cell A m 27823 33600 105840 := by
  apply split_cell (A := A) (m := m) (k := 27823) (l := 33600) (H := 105840) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check67 u v)

private def words68 : Fin 13 → ℕ :=
  ![0x5957857191631a86755d5b1585a19558,
    0x675555c58558568561696255d5b19065,
    0x651855d1585a5546419d5c1a85755c59,
    0x5615d56565601655e57c61555631a964,
    0x6a5506156d5615d5857067190561655e,
    0x15a580671945956d561585a15d5f56159,
    0x575755a184561695756d5519c5957864,
    0x15f1585a164571946a1915756c6158155,
    0x15859064554615506557457164671585a,
    0x15b558595786756154194561686418457,
    0x15d55d5915d5c1585a550595795819c6a,
    0x64164561695b19d5f15d541955c58461,
    0x5a569631a96155c61164645506515c56]

private def factor68 (u v : ℕ) : ℕ :=
  digit (words68 ⟨u % 13, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts68 (u v : ℕ) : Prop :=
  RowCheck (row (factor68 u v)) (27823 + 105840 * u) (78960 + 105840 * v) 1375920

private theorem check68 : ∀ (u v : Fin 13), accepts68 u.val v.val := by decide

theorem cell68 : Cell A m 27823 78960 105840 := by
  apply split_cell (A := A) (m := m) (k := 27823) (l := 78960) (H := 105840) (n := 13) (by decide)
  intro u v
  exact row_cell (row_valid _) (check68 u v)

private def words69 : Fin 3 → ℕ :=
  ![0x11f47115,
    0x11f47115,
    0x11f47115]

private def factor69 (u v : ℕ) : ℕ :=
  digit (words69 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts69 (u v : ℕ) : Prop :=
  RowCheck (row (factor69 u v)) (42943 + 105840 * u) (63840 + 105840 * v) 317520

private theorem check69 : ∀ (u v : Fin 3), accepts69 u.val v.val := by decide

theorem cell69 : Cell A m 42943 63840 105840 := by
  apply split_cell (A := A) (m := m) (k := 42943) (l := 63840) (H := 105840) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check69 u v)

end Erdos203Work.Stripe1680
