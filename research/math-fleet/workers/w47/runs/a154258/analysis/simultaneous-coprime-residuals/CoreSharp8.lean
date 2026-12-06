module

prelude
public import CoreSmallObstruction
public import CheckedRanges
public import Init.Data.Nat.Bitwise.Basic
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace A154258.ResidueCertificate.Core.Sharp8
open A154258.ResidueCertificate A154258.ResidueCertificate.Core
abbrev Shape (n : Nat) : Prop := n=33 ∨ (40≤n ∧ n≤41) ∨ n=43 ∨ (45≤n ∧ n≤46) ∨ (48≤n ∧ n≤59) ∨ (63≤n ∧ n≤67) ∨ (69≤n ∧ n≤90) ∨ 92≤n
def numbers : Array Nat := #[
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x1c21468451639038a40a11018a2042080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x2348884c51b19444c40b19024a30720c0c62,
  0x1e29470851639038a40c2102844062881082,
  0x21080842021080842021080842021080842,
  0x2639478a51a11438a40c2102844062880842,
  0x21080842021080842021080842021080842,
  0x1c21468451639038a40a11018a2042080842,
  0x234886c65113102c640928c1c830510c0c62,
  0x21080842021080842021080842021080842,
  0x2b4908d221b1946503113102c640720c1443,
  0x2639478a51a11438a40c2102844062880842,
  0x2b49084c51b19465030b19024a30720c0c62,
  0x2639470851639038a40a11018a2042080842,
  0x2348884c51b19465030b19024a30510c0c62,
  0x1e29470851639030840a11018a2042080842,
  0x2b4908d221940c44c40b1901c830510c0c62,
  0x2639478a51a11458e40e2903084062880842,
  0x2b49084c51b19465030928c1c830510c0c62,
  0x2639470851a11438a40a11018a2042080842,
  0x234886c65113102c640928c1c830510c0c62,
  0x1e29470851639030840a11018a2042080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x21080842021080842021080842021080842,
  0x2639468451639038a40a11018a2042080842,
  0x213146c65113102c640928c1c830510c0c62,
  0x2e41470851639030840a11018a2042080842,
  0x2b4908d221940c44c40b19024a30720c1443,
  0x3850898e51e29468450e29018a2042080842,
  0x21080842021080842021080842021080842,
  0x2639470851a11458e40a11018a2042080842,
  0x213146c65113102c640928c1c830510c0c62,
  0x1e29470851639030840a11018a2042080842,
  0x41118ad242348865030b1901c830510c0c62,
  0x2639478a51a11438a40c21018a2042080842,
  0x2b49084c51b19465030928c1c830510c0c62,
  0x1c21468451639038a40a11018a2042080842,
  0x213146c65113102c640928c1c830510c0c62,
  0x40510b9051e29470850a11018a2042080842,
  0x3b4948d221940c44c40b1901c830510c0c62,
  0x3850898e51a11458e40e2903084062880842,
  0x43218ad24213146c650928c1c830510c0c62,
  0x2639470851639038a40a11018a2042080842,
  0x41118ed25234882c640928c1c830510c0c62,
  0x2e41478a51639030840a11018a2042080842,
  0x3b494ad241940c44c40b1901c830510c0c62,
  0x2639478a51a11438a40c21018a2042080842,
  0x2b49084c51b19465030928c1c830510c0c62,
  0x2e41470851a11438a40a11018a2042080842,
  0x234886c65113102c640928c1c830510c0c62,
  0x1e29470851639030840a11018a2042080842,
  0x43218ed252b49044c40b1901c830510c0c62,
  0x21080842021080842021080842021080842
]
def divisors : Array Nat := #[
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c283,
  0xc183060c283,
  0xc183061c283,
  0xc183061c283,
  0xc183060c385,
  0xc183061c283,
  0xc183062c383,
  0xc183161c283,
  0xc1831a2c283,
  0xc18d160c385,
  0xc18d161c283,
  0xc1831a2c187,
  0xc1911a0c385,
  0xc1832234583,
  0xc193222c187,
  0xc1932234585,
  0xc1932234583,
  0xc1832644687,
  0xc1972634583,
  0xc1832e4c883,
  0xc1832e44685,
  0xc2972644583,
  0xc2972644383,
  0xc1972634283,
  0xc19d2644283,
  0xc19d065c385,
  0xc183060c183,
  0x7ce852e44187,
  0x7ce971a0c385,
  0xcf9d0a4c583,
  0xcf852e2c187,
  0xcf9d1a2c283,
  0x94e852234583,
  0xc183060c183,
  0xc183060c183,
  0xd29f0a44187,
  0xc183060c183,
  0x154a52644583,
  0xc183060c183,
  0xc183060c183,
  0xad4a50a4c883,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xda87560c291,
  0xdd875e7cb85,
  0x15db54a74983,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xdebb56a4283,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0xc183060c183,
  0x16ccf7ad418b
]
def stamp (n : Nat) (j : Fin 8) : CandidateStamp :=
  let w := (numbers[n]! >>> (j.val * 18)) % 262144
  (w >>> 10, (w >>> 5) % 32, w % 32)
def colors (n : Nat) (j : Fin 7) : Nat := (divisors[n]! >>> (j.val * 7)) % 128
def valid (i : Nat) := if Shape i then decide (DirectFacts 8 2038 i (stamp i))
  else decide (CoversAt i 7 (colors i))

theorem v0_4 : CheckedRange (fun n => valid n = true) 0 4 :=
  checkedRange_of_all valid 0 4 (by decide +kernel)

theorem v4_8 : CheckedRange (fun n => valid n = true) 4 8 :=
  checkedRange_of_all valid 4 4 (by decide +kernel)

theorem v8_12 : CheckedRange (fun n => valid n = true) 8 12 :=
  checkedRange_of_all valid 8 4 (by decide +kernel)

theorem v12_16 : CheckedRange (fun n => valid n = true) 12 16 :=
  checkedRange_of_all valid 12 4 (by decide +kernel)

theorem v16_20 : CheckedRange (fun n => valid n = true) 16 20 :=
  checkedRange_of_all valid 16 4 (by decide +kernel)

theorem v20_24 : CheckedRange (fun n => valid n = true) 20 24 :=
  checkedRange_of_all valid 20 4 (by decide +kernel)

theorem v24_28 : CheckedRange (fun n => valid n = true) 24 28 :=
  checkedRange_of_all valid 24 4 (by decide +kernel)

theorem v28_32 : CheckedRange (fun n => valid n = true) 28 32 :=
  checkedRange_of_all valid 28 4 (by decide +kernel)

theorem v32_36 : CheckedRange (fun n => valid n = true) 32 36 :=
  checkedRange_of_all valid 32 4 (by decide +kernel)

theorem v36_40 : CheckedRange (fun n => valid n = true) 36 40 :=
  checkedRange_of_all valid 36 4 (by decide +kernel)

theorem v40_44 : CheckedRange (fun n => valid n = true) 40 44 :=
  checkedRange_of_all valid 40 4 (by decide +kernel)

theorem v44_48 : CheckedRange (fun n => valid n = true) 44 48 :=
  checkedRange_of_all valid 44 4 (by decide +kernel)

theorem v48_52 : CheckedRange (fun n => valid n = true) 48 52 :=
  checkedRange_of_all valid 48 4 (by decide +kernel)

theorem v52_56 : CheckedRange (fun n => valid n = true) 52 56 :=
  checkedRange_of_all valid 52 4 (by decide +kernel)

theorem v56_60 : CheckedRange (fun n => valid n = true) 56 60 :=
  checkedRange_of_all valid 56 4 (by decide +kernel)

theorem v60_64 : CheckedRange (fun n => valid n = true) 60 64 :=
  checkedRange_of_all valid 60 4 (by decide +kernel)

theorem v64_68 : CheckedRange (fun n => valid n = true) 64 68 :=
  checkedRange_of_all valid 64 4 (by decide +kernel)

theorem v68_72 : CheckedRange (fun n => valid n = true) 68 72 :=
  checkedRange_of_all valid 68 4 (by decide +kernel)

theorem v72_76 : CheckedRange (fun n => valid n = true) 72 76 :=
  checkedRange_of_all valid 72 4 (by decide +kernel)

theorem v76_80 : CheckedRange (fun n => valid n = true) 76 80 :=
  checkedRange_of_all valid 76 4 (by decide +kernel)

theorem v80_84 : CheckedRange (fun n => valid n = true) 80 84 :=
  checkedRange_of_all valid 80 4 (by decide +kernel)

theorem v84_88 : CheckedRange (fun n => valid n = true) 84 88 :=
  checkedRange_of_all valid 84 4 (by decide +kernel)

theorem v88_92 : CheckedRange (fun n => valid n = true) 88 92 :=
  checkedRange_of_all valid 88 4 (by decide +kernel)

theorem v0_8 : CheckedRange (fun n => valid n = true) 0 8 :=
  CheckedRange.merge v0_4 v4_8

theorem v8_16 : CheckedRange (fun n => valid n = true) 8 16 :=
  CheckedRange.merge v8_12 v12_16

theorem v16_24 : CheckedRange (fun n => valid n = true) 16 24 :=
  CheckedRange.merge v16_20 v20_24

theorem v24_32 : CheckedRange (fun n => valid n = true) 24 32 :=
  CheckedRange.merge v24_28 v28_32

theorem v32_40 : CheckedRange (fun n => valid n = true) 32 40 :=
  CheckedRange.merge v32_36 v36_40

theorem v40_48 : CheckedRange (fun n => valid n = true) 40 48 :=
  CheckedRange.merge v40_44 v44_48

theorem v48_56 : CheckedRange (fun n => valid n = true) 48 56 :=
  CheckedRange.merge v48_52 v52_56

theorem v56_64 : CheckedRange (fun n => valid n = true) 56 64 :=
  CheckedRange.merge v56_60 v60_64

theorem v64_72 : CheckedRange (fun n => valid n = true) 64 72 :=
  CheckedRange.merge v64_68 v68_72

theorem v72_80 : CheckedRange (fun n => valid n = true) 72 80 :=
  CheckedRange.merge v72_76 v76_80

theorem v80_88 : CheckedRange (fun n => valid n = true) 80 88 :=
  CheckedRange.merge v80_84 v84_88

theorem v0_16 : CheckedRange (fun n => valid n = true) 0 16 :=
  CheckedRange.merge v0_8 v8_16

theorem v16_32 : CheckedRange (fun n => valid n = true) 16 32 :=
  CheckedRange.merge v16_24 v24_32

theorem v32_48 : CheckedRange (fun n => valid n = true) 32 48 :=
  CheckedRange.merge v32_40 v40_48

theorem v48_64 : CheckedRange (fun n => valid n = true) 48 64 :=
  CheckedRange.merge v48_56 v56_64

theorem v64_80 : CheckedRange (fun n => valid n = true) 64 80 :=
  CheckedRange.merge v64_72 v72_80

theorem v80_92 : CheckedRange (fun n => valid n = true) 80 92 :=
  CheckedRange.merge v80_88 v88_92

theorem v0_32 : CheckedRange (fun n => valid n = true) 0 32 :=
  CheckedRange.merge v0_16 v16_32

theorem v32_64 : CheckedRange (fun n => valid n = true) 32 64 :=
  CheckedRange.merge v32_48 v48_64

theorem v64_92 : CheckedRange (fun n => valid n = true) 64 92 :=
  CheckedRange.merge v64_80 v80_92

theorem v0_64 : CheckedRange (fun n => valid n = true) 0 64 :=
  CheckedRange.merge v0_32 v32_64

theorem v0_92 : CheckedRange (fun n => valid n = true) 0 92 :=
  CheckedRange.merge v0_64 v64_92

theorem finite_iff {n : Nat} (small : n < 92) : (∃ B, CandidateConclusion 8 B n) ↔ Shape n := by
  have cert := v0_92 n (Nat.zero_le _) small
  rcases Classical.em (Shape n) with yes | no
  · exact ⟨fun _ => yes, fun _ => ⟨2038,conclusion_of_direct (stamp n) (of_decide_eq_true (by simpa only [valid,if_pos yes] using cert))⟩⟩
  · refine ⟨?_, fun h => False.elim (no h)⟩
    rintro ⟨B,b⟩
    have cover : CoversAt n 7 (colors n) := of_decide_eq_true (by simpa only [valid,if_neg no] using cert)
    exact False.elim (no_candidates_covered (by omega) (by decide : 7<8) (colors n) cover b)

#print axioms finite_iff
end A154258.ResidueCertificate.Core.Sharp8
