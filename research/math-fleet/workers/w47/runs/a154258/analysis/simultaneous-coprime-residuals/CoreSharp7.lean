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
namespace A154258.ResidueCertificate.Core.Sharp7
open A154258.ResidueCertificate A154258.ResidueCertificate.Core
abbrev Shape (n : Nat) : Prop := (33≤n ∧ n≤35) ∨ (39≤n ∧ n≤41) ∨ (43≤n ∧ n≤59) ∨ (61≤n ∧ n≤67) ∨ 69≤n
def numbers : Array Nat := #[
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x68451639038a40a11018a2042080842,
  0x6c65113102c640928c1c830510c0c62,
  0x70851639030840a11018a2042080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x842021080842021080842021080842,
  0x70851a11458e40c2102844042080842,
  0x6c65113102c640928c1c830510c0c62,
  0x78a51639030840a11018a2042080842,
  0x842021080842021080842021080842,
  0x98e51a11438a40c21018a2042080842,
  0x84c51b19465030928c1c830510c0c62,
  0x68451639038a40a11018a2042080842,
  0x6c65113102c640928c1c830510c0c62,
  0x78a51c21438a40c2102844062881082,
  0x8d221940c44c40b1901c830510c0c62,
  0x98e51e29468450c21018a2042080842,
  0xad24213146c650928c1c830510c0c62,
  0x70851639038a40a11018a2042080842,
  0x8d22213142c640928c1c830510c0c62,
  0x70851639030840a11018a2042080842,
  0x8d221940c44c40b1901c830510c0c62,
  0x78a51a11438a40c21018a2042080842,
  0x84c51b19465030928c1c830510c0c62,
  0x70851a11438a40a11018a2042080842,
  0x6c65113102c640928c1c830510c0c62,
  0x70851639030840a11018a2042080842,
  0x842021080842021080842021080842,
  0x98e51e29438a40c21018a2042080842,
  0xad242131465030b19024a30720c0c62,
  0x68451639038a40a11018a2042080842,
  0x6c65113102c640928c1c830510c0c62,
  0x70851639030840a11018a2042080842,
  0xad242348865030b1901c830510c0c62,
  0x98e51e29468450e29018a2042080842,
  0x842021080842021080842021080842
]
def divisors : Array Nat := #[
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c283,
  0x183060c283,
  0x183061c283,
  0x183061c283,
  0x183060c385,
  0x183061c283,
  0x183062c383,
  0x183161c283,
  0x1831a2c283,
  0x18d160c385,
  0x18d161c283,
  0x1831a2c187,
  0x1911a0c385,
  0x1832234583,
  0x193222c187,
  0x1932234585,
  0x1932234583,
  0x1832644687,
  0x1972634583,
  0x1832e4c883,
  0x1832e44685,
  0x2972644583,
  0x2972644383,
  0x1972634283,
  0x19d2644283,
  0x19d065c385,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0xf9d0a4c583,
  0xf852e2c187,
  0xf9d1a2c283,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x129f0a44187,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x1a87560c291,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x183060c183,
  0x1ebb56a4283
]
def stamp (n : Nat) (j : Fin 7) : CandidateStamp :=
  let w := (numbers[n]! >>> (j.val * 18)) % 262144
  (w >>> 10, (w >>> 5) % 32, w % 32)
def colors (n : Nat) (j : Fin 6) : Nat := (divisors[n]! >>> (j.val * 7)) % 128
def valid (i : Nat) := if Shape i then decide (DirectFacts 7 1211 i (stamp i))
  else decide (CoversAt i 6 (colors i))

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

theorem v68_69 : CheckedRange (fun n => valid n = true) 68 69 :=
  checkedRange_of_all valid 68 1 (by decide +kernel)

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

theorem v64_69 : CheckedRange (fun n => valid n = true) 64 69 :=
  CheckedRange.merge v64_68 v68_69

theorem v0_16 : CheckedRange (fun n => valid n = true) 0 16 :=
  CheckedRange.merge v0_8 v8_16

theorem v16_32 : CheckedRange (fun n => valid n = true) 16 32 :=
  CheckedRange.merge v16_24 v24_32

theorem v32_48 : CheckedRange (fun n => valid n = true) 32 48 :=
  CheckedRange.merge v32_40 v40_48

theorem v48_64 : CheckedRange (fun n => valid n = true) 48 64 :=
  CheckedRange.merge v48_56 v56_64

theorem v0_32 : CheckedRange (fun n => valid n = true) 0 32 :=
  CheckedRange.merge v0_16 v16_32

theorem v32_64 : CheckedRange (fun n => valid n = true) 32 64 :=
  CheckedRange.merge v32_48 v48_64

theorem v0_64 : CheckedRange (fun n => valid n = true) 0 64 :=
  CheckedRange.merge v0_32 v32_64

theorem v0_69 : CheckedRange (fun n => valid n = true) 0 69 :=
  CheckedRange.merge v0_64 v64_69

theorem finite_iff {n : Nat} (small : n < 69) : (∃ B, CandidateConclusion 7 B n) ↔ Shape n := by
  have cert := v0_69 n (Nat.zero_le _) small
  rcases Classical.em (Shape n) with yes | no
  · exact ⟨fun _ => yes, fun _ => ⟨1211,conclusion_of_direct (stamp n) (of_decide_eq_true (by simpa only [valid,if_pos yes] using cert))⟩⟩
  · refine ⟨?_, fun h => False.elim (no h)⟩
    rintro ⟨B,b⟩
    have cover : CoversAt n 6 (colors n) := of_decide_eq_true (by simpa only [valid,if_neg no] using cert)
    exact False.elim (no_candidates_covered (by omega) (by decide : 6<7) (colors n) cover b)

#print axioms finite_iff
end A154258.ResidueCertificate.Core.Sharp7
