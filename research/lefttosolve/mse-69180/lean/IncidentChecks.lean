import IncidentCertificate

/-! Finite checks for full socket polygons and the 855 shared-node strut pairs.
Each leaf proof reduces a decidable proposition in the Lean kernel. -/

namespace PerkelCertificate

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private abbrev Block (P : Nat → Prop) (start count : Nat) : Prop :=
  ∀ i ∈ List.range' start count, P i

private theorem appendBlock {P : Nat → Prop} {start left right : Nat}
    (h₁ : Block P start left) (h₂ : Block P (start + left) right) :
    Block P start (left + right) := by
  intro i hi
  rw [← List.range'_append_1] at hi
  exact (List.mem_append.mp hi).elim (h₁ i) (h₂ i)

private abbrev IncidentIndex (i : Nat) : Prop :=
  IncidentRowCheck Data.incidentRows[i]!

/-- Each six-valent vertex contributes 15 rows. Searching its own short interval
leaves the global coverage theorem independent of the order of other intervals. -/
private noncomputable def LocalCovered (i j v : Nat) : Prop :=
  ∃ k ∈ List.range' (15 * v) 15, k < Data.incidentRows.size ∧
    Data.incidentRows[k]!.1 = v ∧ Data.incidentRows[k]!.2.1 = i ∧ Data.incidentRows[k]!.2.2.1 = j

private noncomputable instance (i j v : Nat) : Decidable (LocalCovered i j v) := by
  unfold LocalCovered
  infer_instance

private noncomputable def LocalCoverage (i : Nat) : Prop :=
  ∀ j ∈ List.range 171, i < j →
    ∀ v ∈ [witness.rods[i]!.u, witness.rods[i]!.v], isEnd witness.rods[j]! v →
      LocalCovered i j v

private noncomputable instance (i : Nat) : Decidable (LocalCoverage i) := by
  unfold LocalCoverage
  infer_instance

private theorem localCoverage_sound (i : Nat) (h : LocalCoverage i) : IncidentCoverageRow i := by
  intro j hj hij v hv hev
  obtain ⟨k, _, hk, hv', hi', hj'⟩ := h j hj hij v hv hev
  refine ⟨Data.incidentRows[k]!, ?_, hv', hi', hj'⟩
  rw [getElem!_pos Data.incidentRows k hk]
  exact Array.getElem_mem_toList hk


private theorem attachment_0 : Block AttachmentCheck 0 4 := by decide +kernel

private theorem attachment_4 : Block AttachmentCheck 4 4 := by decide +kernel

private theorem attachment_8 : Block AttachmentCheck 8 4 := by decide +kernel

private theorem attachment_12 : Block AttachmentCheck 12 4 := by decide +kernel

private theorem attachment_16 : Block AttachmentCheck 16 4 := by decide +kernel

private theorem attachment_20 : Block AttachmentCheck 20 4 := by decide +kernel

private theorem attachment_24 : Block AttachmentCheck 24 4 := by decide +kernel

private theorem attachment_28 : Block AttachmentCheck 28 4 := by decide +kernel

private theorem attachment_32 : Block AttachmentCheck 32 4 := by decide +kernel

private theorem attachment_36 : Block AttachmentCheck 36 4 := by decide +kernel

private theorem attachment_40 : Block AttachmentCheck 40 4 := by decide +kernel

private theorem attachment_44 : Block AttachmentCheck 44 4 := by decide +kernel

private theorem attachment_48 : Block AttachmentCheck 48 4 := by decide +kernel

private theorem attachment_52 : Block AttachmentCheck 52 4 := by decide +kernel

private theorem attachment_56 : Block AttachmentCheck 56 4 := by decide +kernel

private theorem attachment_60 : Block AttachmentCheck 60 4 := by decide +kernel

private theorem attachment_64 : Block AttachmentCheck 64 4 := by decide +kernel

private theorem attachment_68 : Block AttachmentCheck 68 4 := by decide +kernel

private theorem attachment_72 : Block AttachmentCheck 72 4 := by decide +kernel

private theorem attachment_76 : Block AttachmentCheck 76 4 := by decide +kernel

private theorem attachment_80 : Block AttachmentCheck 80 4 := by decide +kernel

private theorem attachment_84 : Block AttachmentCheck 84 4 := by decide +kernel

private theorem attachment_88 : Block AttachmentCheck 88 4 := by decide +kernel

private theorem attachment_92 : Block AttachmentCheck 92 4 := by decide +kernel

private theorem attachment_96 : Block AttachmentCheck 96 4 := by decide +kernel

private theorem attachment_100 : Block AttachmentCheck 100 4 := by decide +kernel

private theorem attachment_104 : Block AttachmentCheck 104 4 := by decide +kernel

private theorem attachment_108 : Block AttachmentCheck 108 4 := by decide +kernel

private theorem attachment_112 : Block AttachmentCheck 112 4 := by decide +kernel

private theorem attachment_116 : Block AttachmentCheck 116 4 := by decide +kernel

private theorem attachment_120 : Block AttachmentCheck 120 4 := by decide +kernel

private theorem attachment_124 : Block AttachmentCheck 124 4 := by decide +kernel

private theorem attachment_128 : Block AttachmentCheck 128 4 := by decide +kernel

private theorem attachment_132 : Block AttachmentCheck 132 4 := by decide +kernel

private theorem attachment_136 : Block AttachmentCheck 136 4 := by decide +kernel

private theorem attachment_140 : Block AttachmentCheck 140 4 := by decide +kernel

private theorem attachment_144 : Block AttachmentCheck 144 4 := by decide +kernel

private theorem attachment_148 : Block AttachmentCheck 148 4 := by decide +kernel

private theorem attachment_152 : Block AttachmentCheck 152 4 := by decide +kernel

private theorem attachment_156 : Block AttachmentCheck 156 4 := by decide +kernel

private theorem attachment_160 : Block AttachmentCheck 160 4 := by decide +kernel

private theorem attachment_164 : Block AttachmentCheck 164 4 := by decide +kernel

private theorem attachment_168 : Block AttachmentCheck 168 3 := by decide +kernel

private theorem attachment_0_to_8 : Block AttachmentCheck 0 8 :=
  appendBlock (start := 0) (left := 4) (right := 4) attachment_0 attachment_4

private theorem attachment_8_to_16 : Block AttachmentCheck 8 8 :=
  appendBlock (start := 8) (left := 4) (right := 4) attachment_8 attachment_12

private theorem attachment_16_to_24 : Block AttachmentCheck 16 8 :=
  appendBlock (start := 16) (left := 4) (right := 4) attachment_16 attachment_20

private theorem attachment_24_to_32 : Block AttachmentCheck 24 8 :=
  appendBlock (start := 24) (left := 4) (right := 4) attachment_24 attachment_28

private theorem attachment_32_to_40 : Block AttachmentCheck 32 8 :=
  appendBlock (start := 32) (left := 4) (right := 4) attachment_32 attachment_36

private theorem attachment_40_to_48 : Block AttachmentCheck 40 8 :=
  appendBlock (start := 40) (left := 4) (right := 4) attachment_40 attachment_44

private theorem attachment_48_to_56 : Block AttachmentCheck 48 8 :=
  appendBlock (start := 48) (left := 4) (right := 4) attachment_48 attachment_52

private theorem attachment_56_to_64 : Block AttachmentCheck 56 8 :=
  appendBlock (start := 56) (left := 4) (right := 4) attachment_56 attachment_60

private theorem attachment_64_to_72 : Block AttachmentCheck 64 8 :=
  appendBlock (start := 64) (left := 4) (right := 4) attachment_64 attachment_68

private theorem attachment_72_to_80 : Block AttachmentCheck 72 8 :=
  appendBlock (start := 72) (left := 4) (right := 4) attachment_72 attachment_76

private theorem attachment_80_to_88 : Block AttachmentCheck 80 8 :=
  appendBlock (start := 80) (left := 4) (right := 4) attachment_80 attachment_84

private theorem attachment_88_to_96 : Block AttachmentCheck 88 8 :=
  appendBlock (start := 88) (left := 4) (right := 4) attachment_88 attachment_92

private theorem attachment_96_to_104 : Block AttachmentCheck 96 8 :=
  appendBlock (start := 96) (left := 4) (right := 4) attachment_96 attachment_100

private theorem attachment_104_to_112 : Block AttachmentCheck 104 8 :=
  appendBlock (start := 104) (left := 4) (right := 4) attachment_104 attachment_108

private theorem attachment_112_to_120 : Block AttachmentCheck 112 8 :=
  appendBlock (start := 112) (left := 4) (right := 4) attachment_112 attachment_116

private theorem attachment_120_to_128 : Block AttachmentCheck 120 8 :=
  appendBlock (start := 120) (left := 4) (right := 4) attachment_120 attachment_124

private theorem attachment_128_to_136 : Block AttachmentCheck 128 8 :=
  appendBlock (start := 128) (left := 4) (right := 4) attachment_128 attachment_132

private theorem attachment_136_to_144 : Block AttachmentCheck 136 8 :=
  appendBlock (start := 136) (left := 4) (right := 4) attachment_136 attachment_140

private theorem attachment_144_to_152 : Block AttachmentCheck 144 8 :=
  appendBlock (start := 144) (left := 4) (right := 4) attachment_144 attachment_148

private theorem attachment_152_to_160 : Block AttachmentCheck 152 8 :=
  appendBlock (start := 152) (left := 4) (right := 4) attachment_152 attachment_156

private theorem attachment_160_to_168 : Block AttachmentCheck 160 8 :=
  appendBlock (start := 160) (left := 4) (right := 4) attachment_160 attachment_164

private theorem attachment_0_to_16 : Block AttachmentCheck 0 16 :=
  appendBlock (start := 0) (left := 8) (right := 8) attachment_0_to_8 attachment_8_to_16

private theorem attachment_16_to_32 : Block AttachmentCheck 16 16 :=
  appendBlock (start := 16) (left := 8) (right := 8) attachment_16_to_24 attachment_24_to_32

private theorem attachment_32_to_48 : Block AttachmentCheck 32 16 :=
  appendBlock (start := 32) (left := 8) (right := 8) attachment_32_to_40 attachment_40_to_48

private theorem attachment_48_to_64 : Block AttachmentCheck 48 16 :=
  appendBlock (start := 48) (left := 8) (right := 8) attachment_48_to_56 attachment_56_to_64

private theorem attachment_64_to_80 : Block AttachmentCheck 64 16 :=
  appendBlock (start := 64) (left := 8) (right := 8) attachment_64_to_72 attachment_72_to_80

private theorem attachment_80_to_96 : Block AttachmentCheck 80 16 :=
  appendBlock (start := 80) (left := 8) (right := 8) attachment_80_to_88 attachment_88_to_96

private theorem attachment_96_to_112 : Block AttachmentCheck 96 16 :=
  appendBlock (start := 96) (left := 8) (right := 8) attachment_96_to_104 attachment_104_to_112

private theorem attachment_112_to_128 : Block AttachmentCheck 112 16 :=
  appendBlock (start := 112) (left := 8) (right := 8) attachment_112_to_120 attachment_120_to_128

private theorem attachment_128_to_144 : Block AttachmentCheck 128 16 :=
  appendBlock (start := 128) (left := 8) (right := 8) attachment_128_to_136 attachment_136_to_144

private theorem attachment_144_to_160 : Block AttachmentCheck 144 16 :=
  appendBlock (start := 144) (left := 8) (right := 8) attachment_144_to_152 attachment_152_to_160

private theorem attachment_160_to_171 : Block AttachmentCheck 160 11 :=
  appendBlock (start := 160) (left := 8) (right := 3) attachment_160_to_168 attachment_168

private theorem attachment_0_to_32 : Block AttachmentCheck 0 32 :=
  appendBlock (start := 0) (left := 16) (right := 16) attachment_0_to_16 attachment_16_to_32

private theorem attachment_32_to_64 : Block AttachmentCheck 32 32 :=
  appendBlock (start := 32) (left := 16) (right := 16) attachment_32_to_48 attachment_48_to_64

private theorem attachment_64_to_96 : Block AttachmentCheck 64 32 :=
  appendBlock (start := 64) (left := 16) (right := 16) attachment_64_to_80 attachment_80_to_96

private theorem attachment_96_to_128 : Block AttachmentCheck 96 32 :=
  appendBlock (start := 96) (left := 16) (right := 16) attachment_96_to_112 attachment_112_to_128

private theorem attachment_128_to_160 : Block AttachmentCheck 128 32 :=
  appendBlock (start := 128) (left := 16) (right := 16) attachment_128_to_144 attachment_144_to_160

private theorem attachment_0_to_64 : Block AttachmentCheck 0 64 :=
  appendBlock (start := 0) (left := 32) (right := 32) attachment_0_to_32 attachment_32_to_64

private theorem attachment_64_to_128 : Block AttachmentCheck 64 64 :=
  appendBlock (start := 64) (left := 32) (right := 32) attachment_64_to_96 attachment_96_to_128

private theorem attachment_128_to_171 : Block AttachmentCheck 128 43 :=
  appendBlock (start := 128) (left := 32) (right := 11) attachment_128_to_160 attachment_160_to_171

private theorem attachment_0_to_128 : Block AttachmentCheck 0 128 :=
  appendBlock (start := 0) (left := 64) (right := 64) attachment_0_to_64 attachment_64_to_128

private theorem attachment_0_to_171 : Block AttachmentCheck 0 171 :=
  appendBlock (start := 0) (left := 128) (right := 43) attachment_0_to_128 attachment_128_to_171

theorem attachments_checked : ∀ i ∈ List.range 171, AttachmentCheck i := by
  rw [List.range_eq_range']
  exact attachment_0_to_171


private theorem incident_0 : Block IncidentIndex 0 8 := by decide +kernel

private theorem incident_8 : Block IncidentIndex 8 8 := by decide +kernel

private theorem incident_16 : Block IncidentIndex 16 8 := by decide +kernel

private theorem incident_24 : Block IncidentIndex 24 8 := by decide +kernel

private theorem incident_32 : Block IncidentIndex 32 8 := by decide +kernel

private theorem incident_40 : Block IncidentIndex 40 8 := by decide +kernel

private theorem incident_48 : Block IncidentIndex 48 8 := by decide +kernel

private theorem incident_56 : Block IncidentIndex 56 8 := by decide +kernel

private theorem incident_64 : Block IncidentIndex 64 8 := by decide +kernel

private theorem incident_72 : Block IncidentIndex 72 8 := by decide +kernel

private theorem incident_80 : Block IncidentIndex 80 8 := by decide +kernel

private theorem incident_88 : Block IncidentIndex 88 8 := by decide +kernel

private theorem incident_96 : Block IncidentIndex 96 8 := by decide +kernel

private theorem incident_104 : Block IncidentIndex 104 8 := by decide +kernel

private theorem incident_112 : Block IncidentIndex 112 8 := by decide +kernel

private theorem incident_120 : Block IncidentIndex 120 8 := by decide +kernel

private theorem incident_128 : Block IncidentIndex 128 8 := by decide +kernel

private theorem incident_136 : Block IncidentIndex 136 8 := by decide +kernel

private theorem incident_144 : Block IncidentIndex 144 8 := by decide +kernel

private theorem incident_152 : Block IncidentIndex 152 8 := by decide +kernel

private theorem incident_160 : Block IncidentIndex 160 8 := by decide +kernel

private theorem incident_168 : Block IncidentIndex 168 8 := by decide +kernel

private theorem incident_176 : Block IncidentIndex 176 8 := by decide +kernel

private theorem incident_184 : Block IncidentIndex 184 8 := by decide +kernel

private theorem incident_192 : Block IncidentIndex 192 8 := by decide +kernel

private theorem incident_200 : Block IncidentIndex 200 8 := by decide +kernel

private theorem incident_208 : Block IncidentIndex 208 8 := by decide +kernel

private theorem incident_216 : Block IncidentIndex 216 8 := by decide +kernel

private theorem incident_224 : Block IncidentIndex 224 8 := by decide +kernel

private theorem incident_232 : Block IncidentIndex 232 8 := by decide +kernel

private theorem incident_240 : Block IncidentIndex 240 8 := by decide +kernel

private theorem incident_248 : Block IncidentIndex 248 8 := by decide +kernel

private theorem incident_256 : Block IncidentIndex 256 8 := by decide +kernel

private theorem incident_264 : Block IncidentIndex 264 8 := by decide +kernel

private theorem incident_272 : Block IncidentIndex 272 8 := by decide +kernel

private theorem incident_280 : Block IncidentIndex 280 8 := by decide +kernel

private theorem incident_288 : Block IncidentIndex 288 8 := by decide +kernel

private theorem incident_296 : Block IncidentIndex 296 8 := by decide +kernel

private theorem incident_304 : Block IncidentIndex 304 8 := by decide +kernel

private theorem incident_312 : Block IncidentIndex 312 8 := by decide +kernel

private theorem incident_320 : Block IncidentIndex 320 8 := by decide +kernel

private theorem incident_328 : Block IncidentIndex 328 8 := by decide +kernel

private theorem incident_336 : Block IncidentIndex 336 8 := by decide +kernel

private theorem incident_344 : Block IncidentIndex 344 8 := by decide +kernel

private theorem incident_352 : Block IncidentIndex 352 8 := by decide +kernel

private theorem incident_360 : Block IncidentIndex 360 8 := by decide +kernel

private theorem incident_368 : Block IncidentIndex 368 8 := by decide +kernel

private theorem incident_376 : Block IncidentIndex 376 8 := by decide +kernel

private theorem incident_384 : Block IncidentIndex 384 8 := by decide +kernel

private theorem incident_392 : Block IncidentIndex 392 8 := by decide +kernel

private theorem incident_400 : Block IncidentIndex 400 8 := by decide +kernel

private theorem incident_408 : Block IncidentIndex 408 8 := by decide +kernel

private theorem incident_416 : Block IncidentIndex 416 8 := by decide +kernel

private theorem incident_424 : Block IncidentIndex 424 8 := by decide +kernel

private theorem incident_432 : Block IncidentIndex 432 8 := by decide +kernel

private theorem incident_440 : Block IncidentIndex 440 8 := by decide +kernel

private theorem incident_448 : Block IncidentIndex 448 8 := by decide +kernel

private theorem incident_456 : Block IncidentIndex 456 8 := by decide +kernel

private theorem incident_464 : Block IncidentIndex 464 8 := by decide +kernel

private theorem incident_472 : Block IncidentIndex 472 8 := by decide +kernel

private theorem incident_480 : Block IncidentIndex 480 8 := by decide +kernel

private theorem incident_488 : Block IncidentIndex 488 8 := by decide +kernel

private theorem incident_496 : Block IncidentIndex 496 8 := by decide +kernel

private theorem incident_504 : Block IncidentIndex 504 8 := by decide +kernel

private theorem incident_512 : Block IncidentIndex 512 8 := by decide +kernel

private theorem incident_520 : Block IncidentIndex 520 8 := by decide +kernel

private theorem incident_528 : Block IncidentIndex 528 8 := by decide +kernel

private theorem incident_536 : Block IncidentIndex 536 8 := by decide +kernel

private theorem incident_544 : Block IncidentIndex 544 8 := by decide +kernel

private theorem incident_552 : Block IncidentIndex 552 8 := by decide +kernel

private theorem incident_560 : Block IncidentIndex 560 8 := by decide +kernel

private theorem incident_568 : Block IncidentIndex 568 8 := by decide +kernel

private theorem incident_576 : Block IncidentIndex 576 8 := by decide +kernel

private theorem incident_584 : Block IncidentIndex 584 8 := by decide +kernel

private theorem incident_592 : Block IncidentIndex 592 8 := by decide +kernel

private theorem incident_600 : Block IncidentIndex 600 8 := by decide +kernel

private theorem incident_608 : Block IncidentIndex 608 8 := by decide +kernel

private theorem incident_616 : Block IncidentIndex 616 8 := by decide +kernel

private theorem incident_624 : Block IncidentIndex 624 8 := by decide +kernel

private theorem incident_632 : Block IncidentIndex 632 8 := by decide +kernel

private theorem incident_640 : Block IncidentIndex 640 8 := by decide +kernel

private theorem incident_648 : Block IncidentIndex 648 8 := by decide +kernel

private theorem incident_656 : Block IncidentIndex 656 8 := by decide +kernel

private theorem incident_664 : Block IncidentIndex 664 8 := by decide +kernel

private theorem incident_672 : Block IncidentIndex 672 8 := by decide +kernel

private theorem incident_680 : Block IncidentIndex 680 8 := by decide +kernel

private theorem incident_688 : Block IncidentIndex 688 8 := by decide +kernel

private theorem incident_696 : Block IncidentIndex 696 8 := by decide +kernel

private theorem incident_704 : Block IncidentIndex 704 8 := by decide +kernel

private theorem incident_712 : Block IncidentIndex 712 8 := by decide +kernel

private theorem incident_720 : Block IncidentIndex 720 8 := by decide +kernel

private theorem incident_728 : Block IncidentIndex 728 8 := by decide +kernel

private theorem incident_736 : Block IncidentIndex 736 8 := by decide +kernel

private theorem incident_744 : Block IncidentIndex 744 8 := by decide +kernel

private theorem incident_752 : Block IncidentIndex 752 8 := by decide +kernel

private theorem incident_760 : Block IncidentIndex 760 8 := by decide +kernel

private theorem incident_768 : Block IncidentIndex 768 8 := by decide +kernel

private theorem incident_776 : Block IncidentIndex 776 8 := by decide +kernel

private theorem incident_784 : Block IncidentIndex 784 8 := by decide +kernel

private theorem incident_792 : Block IncidentIndex 792 8 := by decide +kernel

private theorem incident_800 : Block IncidentIndex 800 8 := by decide +kernel

private theorem incident_808 : Block IncidentIndex 808 8 := by decide +kernel

private theorem incident_816 : Block IncidentIndex 816 8 := by decide +kernel

private theorem incident_824 : Block IncidentIndex 824 8 := by decide +kernel

private theorem incident_832 : Block IncidentIndex 832 8 := by decide +kernel

private theorem incident_840 : Block IncidentIndex 840 8 := by decide +kernel

private theorem incident_848 : Block IncidentIndex 848 7 := by decide +kernel

private theorem incident_0_to_16 : Block IncidentIndex 0 16 :=
  appendBlock (start := 0) (left := 8) (right := 8) incident_0 incident_8

private theorem incident_16_to_32 : Block IncidentIndex 16 16 :=
  appendBlock (start := 16) (left := 8) (right := 8) incident_16 incident_24

private theorem incident_32_to_48 : Block IncidentIndex 32 16 :=
  appendBlock (start := 32) (left := 8) (right := 8) incident_32 incident_40

private theorem incident_48_to_64 : Block IncidentIndex 48 16 :=
  appendBlock (start := 48) (left := 8) (right := 8) incident_48 incident_56

private theorem incident_64_to_80 : Block IncidentIndex 64 16 :=
  appendBlock (start := 64) (left := 8) (right := 8) incident_64 incident_72

private theorem incident_80_to_96 : Block IncidentIndex 80 16 :=
  appendBlock (start := 80) (left := 8) (right := 8) incident_80 incident_88

private theorem incident_96_to_112 : Block IncidentIndex 96 16 :=
  appendBlock (start := 96) (left := 8) (right := 8) incident_96 incident_104

private theorem incident_112_to_128 : Block IncidentIndex 112 16 :=
  appendBlock (start := 112) (left := 8) (right := 8) incident_112 incident_120

private theorem incident_128_to_144 : Block IncidentIndex 128 16 :=
  appendBlock (start := 128) (left := 8) (right := 8) incident_128 incident_136

private theorem incident_144_to_160 : Block IncidentIndex 144 16 :=
  appendBlock (start := 144) (left := 8) (right := 8) incident_144 incident_152

private theorem incident_160_to_176 : Block IncidentIndex 160 16 :=
  appendBlock (start := 160) (left := 8) (right := 8) incident_160 incident_168

private theorem incident_176_to_192 : Block IncidentIndex 176 16 :=
  appendBlock (start := 176) (left := 8) (right := 8) incident_176 incident_184

private theorem incident_192_to_208 : Block IncidentIndex 192 16 :=
  appendBlock (start := 192) (left := 8) (right := 8) incident_192 incident_200

private theorem incident_208_to_224 : Block IncidentIndex 208 16 :=
  appendBlock (start := 208) (left := 8) (right := 8) incident_208 incident_216

private theorem incident_224_to_240 : Block IncidentIndex 224 16 :=
  appendBlock (start := 224) (left := 8) (right := 8) incident_224 incident_232

private theorem incident_240_to_256 : Block IncidentIndex 240 16 :=
  appendBlock (start := 240) (left := 8) (right := 8) incident_240 incident_248

private theorem incident_256_to_272 : Block IncidentIndex 256 16 :=
  appendBlock (start := 256) (left := 8) (right := 8) incident_256 incident_264

private theorem incident_272_to_288 : Block IncidentIndex 272 16 :=
  appendBlock (start := 272) (left := 8) (right := 8) incident_272 incident_280

private theorem incident_288_to_304 : Block IncidentIndex 288 16 :=
  appendBlock (start := 288) (left := 8) (right := 8) incident_288 incident_296

private theorem incident_304_to_320 : Block IncidentIndex 304 16 :=
  appendBlock (start := 304) (left := 8) (right := 8) incident_304 incident_312

private theorem incident_320_to_336 : Block IncidentIndex 320 16 :=
  appendBlock (start := 320) (left := 8) (right := 8) incident_320 incident_328

private theorem incident_336_to_352 : Block IncidentIndex 336 16 :=
  appendBlock (start := 336) (left := 8) (right := 8) incident_336 incident_344

private theorem incident_352_to_368 : Block IncidentIndex 352 16 :=
  appendBlock (start := 352) (left := 8) (right := 8) incident_352 incident_360

private theorem incident_368_to_384 : Block IncidentIndex 368 16 :=
  appendBlock (start := 368) (left := 8) (right := 8) incident_368 incident_376

private theorem incident_384_to_400 : Block IncidentIndex 384 16 :=
  appendBlock (start := 384) (left := 8) (right := 8) incident_384 incident_392

private theorem incident_400_to_416 : Block IncidentIndex 400 16 :=
  appendBlock (start := 400) (left := 8) (right := 8) incident_400 incident_408

private theorem incident_416_to_432 : Block IncidentIndex 416 16 :=
  appendBlock (start := 416) (left := 8) (right := 8) incident_416 incident_424

private theorem incident_432_to_448 : Block IncidentIndex 432 16 :=
  appendBlock (start := 432) (left := 8) (right := 8) incident_432 incident_440

private theorem incident_448_to_464 : Block IncidentIndex 448 16 :=
  appendBlock (start := 448) (left := 8) (right := 8) incident_448 incident_456

private theorem incident_464_to_480 : Block IncidentIndex 464 16 :=
  appendBlock (start := 464) (left := 8) (right := 8) incident_464 incident_472

private theorem incident_480_to_496 : Block IncidentIndex 480 16 :=
  appendBlock (start := 480) (left := 8) (right := 8) incident_480 incident_488

private theorem incident_496_to_512 : Block IncidentIndex 496 16 :=
  appendBlock (start := 496) (left := 8) (right := 8) incident_496 incident_504

private theorem incident_512_to_528 : Block IncidentIndex 512 16 :=
  appendBlock (start := 512) (left := 8) (right := 8) incident_512 incident_520

private theorem incident_528_to_544 : Block IncidentIndex 528 16 :=
  appendBlock (start := 528) (left := 8) (right := 8) incident_528 incident_536

private theorem incident_544_to_560 : Block IncidentIndex 544 16 :=
  appendBlock (start := 544) (left := 8) (right := 8) incident_544 incident_552

private theorem incident_560_to_576 : Block IncidentIndex 560 16 :=
  appendBlock (start := 560) (left := 8) (right := 8) incident_560 incident_568

private theorem incident_576_to_592 : Block IncidentIndex 576 16 :=
  appendBlock (start := 576) (left := 8) (right := 8) incident_576 incident_584

private theorem incident_592_to_608 : Block IncidentIndex 592 16 :=
  appendBlock (start := 592) (left := 8) (right := 8) incident_592 incident_600

private theorem incident_608_to_624 : Block IncidentIndex 608 16 :=
  appendBlock (start := 608) (left := 8) (right := 8) incident_608 incident_616

private theorem incident_624_to_640 : Block IncidentIndex 624 16 :=
  appendBlock (start := 624) (left := 8) (right := 8) incident_624 incident_632

private theorem incident_640_to_656 : Block IncidentIndex 640 16 :=
  appendBlock (start := 640) (left := 8) (right := 8) incident_640 incident_648

private theorem incident_656_to_672 : Block IncidentIndex 656 16 :=
  appendBlock (start := 656) (left := 8) (right := 8) incident_656 incident_664

private theorem incident_672_to_688 : Block IncidentIndex 672 16 :=
  appendBlock (start := 672) (left := 8) (right := 8) incident_672 incident_680

private theorem incident_688_to_704 : Block IncidentIndex 688 16 :=
  appendBlock (start := 688) (left := 8) (right := 8) incident_688 incident_696

private theorem incident_704_to_720 : Block IncidentIndex 704 16 :=
  appendBlock (start := 704) (left := 8) (right := 8) incident_704 incident_712

private theorem incident_720_to_736 : Block IncidentIndex 720 16 :=
  appendBlock (start := 720) (left := 8) (right := 8) incident_720 incident_728

private theorem incident_736_to_752 : Block IncidentIndex 736 16 :=
  appendBlock (start := 736) (left := 8) (right := 8) incident_736 incident_744

private theorem incident_752_to_768 : Block IncidentIndex 752 16 :=
  appendBlock (start := 752) (left := 8) (right := 8) incident_752 incident_760

private theorem incident_768_to_784 : Block IncidentIndex 768 16 :=
  appendBlock (start := 768) (left := 8) (right := 8) incident_768 incident_776

private theorem incident_784_to_800 : Block IncidentIndex 784 16 :=
  appendBlock (start := 784) (left := 8) (right := 8) incident_784 incident_792

private theorem incident_800_to_816 : Block IncidentIndex 800 16 :=
  appendBlock (start := 800) (left := 8) (right := 8) incident_800 incident_808

private theorem incident_816_to_832 : Block IncidentIndex 816 16 :=
  appendBlock (start := 816) (left := 8) (right := 8) incident_816 incident_824

private theorem incident_832_to_848 : Block IncidentIndex 832 16 :=
  appendBlock (start := 832) (left := 8) (right := 8) incident_832 incident_840

private theorem incident_0_to_32 : Block IncidentIndex 0 32 :=
  appendBlock (start := 0) (left := 16) (right := 16) incident_0_to_16 incident_16_to_32

private theorem incident_32_to_64 : Block IncidentIndex 32 32 :=
  appendBlock (start := 32) (left := 16) (right := 16) incident_32_to_48 incident_48_to_64

private theorem incident_64_to_96 : Block IncidentIndex 64 32 :=
  appendBlock (start := 64) (left := 16) (right := 16) incident_64_to_80 incident_80_to_96

private theorem incident_96_to_128 : Block IncidentIndex 96 32 :=
  appendBlock (start := 96) (left := 16) (right := 16) incident_96_to_112 incident_112_to_128

private theorem incident_128_to_160 : Block IncidentIndex 128 32 :=
  appendBlock (start := 128) (left := 16) (right := 16) incident_128_to_144 incident_144_to_160

private theorem incident_160_to_192 : Block IncidentIndex 160 32 :=
  appendBlock (start := 160) (left := 16) (right := 16) incident_160_to_176 incident_176_to_192

private theorem incident_192_to_224 : Block IncidentIndex 192 32 :=
  appendBlock (start := 192) (left := 16) (right := 16) incident_192_to_208 incident_208_to_224

private theorem incident_224_to_256 : Block IncidentIndex 224 32 :=
  appendBlock (start := 224) (left := 16) (right := 16) incident_224_to_240 incident_240_to_256

private theorem incident_256_to_288 : Block IncidentIndex 256 32 :=
  appendBlock (start := 256) (left := 16) (right := 16) incident_256_to_272 incident_272_to_288

private theorem incident_288_to_320 : Block IncidentIndex 288 32 :=
  appendBlock (start := 288) (left := 16) (right := 16) incident_288_to_304 incident_304_to_320

private theorem incident_320_to_352 : Block IncidentIndex 320 32 :=
  appendBlock (start := 320) (left := 16) (right := 16) incident_320_to_336 incident_336_to_352

private theorem incident_352_to_384 : Block IncidentIndex 352 32 :=
  appendBlock (start := 352) (left := 16) (right := 16) incident_352_to_368 incident_368_to_384

private theorem incident_384_to_416 : Block IncidentIndex 384 32 :=
  appendBlock (start := 384) (left := 16) (right := 16) incident_384_to_400 incident_400_to_416

private theorem incident_416_to_448 : Block IncidentIndex 416 32 :=
  appendBlock (start := 416) (left := 16) (right := 16) incident_416_to_432 incident_432_to_448

private theorem incident_448_to_480 : Block IncidentIndex 448 32 :=
  appendBlock (start := 448) (left := 16) (right := 16) incident_448_to_464 incident_464_to_480

private theorem incident_480_to_512 : Block IncidentIndex 480 32 :=
  appendBlock (start := 480) (left := 16) (right := 16) incident_480_to_496 incident_496_to_512

private theorem incident_512_to_544 : Block IncidentIndex 512 32 :=
  appendBlock (start := 512) (left := 16) (right := 16) incident_512_to_528 incident_528_to_544

private theorem incident_544_to_576 : Block IncidentIndex 544 32 :=
  appendBlock (start := 544) (left := 16) (right := 16) incident_544_to_560 incident_560_to_576

private theorem incident_576_to_608 : Block IncidentIndex 576 32 :=
  appendBlock (start := 576) (left := 16) (right := 16) incident_576_to_592 incident_592_to_608

private theorem incident_608_to_640 : Block IncidentIndex 608 32 :=
  appendBlock (start := 608) (left := 16) (right := 16) incident_608_to_624 incident_624_to_640

private theorem incident_640_to_672 : Block IncidentIndex 640 32 :=
  appendBlock (start := 640) (left := 16) (right := 16) incident_640_to_656 incident_656_to_672

private theorem incident_672_to_704 : Block IncidentIndex 672 32 :=
  appendBlock (start := 672) (left := 16) (right := 16) incident_672_to_688 incident_688_to_704

private theorem incident_704_to_736 : Block IncidentIndex 704 32 :=
  appendBlock (start := 704) (left := 16) (right := 16) incident_704_to_720 incident_720_to_736

private theorem incident_736_to_768 : Block IncidentIndex 736 32 :=
  appendBlock (start := 736) (left := 16) (right := 16) incident_736_to_752 incident_752_to_768

private theorem incident_768_to_800 : Block IncidentIndex 768 32 :=
  appendBlock (start := 768) (left := 16) (right := 16) incident_768_to_784 incident_784_to_800

private theorem incident_800_to_832 : Block IncidentIndex 800 32 :=
  appendBlock (start := 800) (left := 16) (right := 16) incident_800_to_816 incident_816_to_832

private theorem incident_832_to_855 : Block IncidentIndex 832 23 :=
  appendBlock (start := 832) (left := 16) (right := 7) incident_832_to_848 incident_848

private theorem incident_0_to_64 : Block IncidentIndex 0 64 :=
  appendBlock (start := 0) (left := 32) (right := 32) incident_0_to_32 incident_32_to_64

private theorem incident_64_to_128 : Block IncidentIndex 64 64 :=
  appendBlock (start := 64) (left := 32) (right := 32) incident_64_to_96 incident_96_to_128

private theorem incident_128_to_192 : Block IncidentIndex 128 64 :=
  appendBlock (start := 128) (left := 32) (right := 32) incident_128_to_160 incident_160_to_192

private theorem incident_192_to_256 : Block IncidentIndex 192 64 :=
  appendBlock (start := 192) (left := 32) (right := 32) incident_192_to_224 incident_224_to_256

private theorem incident_256_to_320 : Block IncidentIndex 256 64 :=
  appendBlock (start := 256) (left := 32) (right := 32) incident_256_to_288 incident_288_to_320

private theorem incident_320_to_384 : Block IncidentIndex 320 64 :=
  appendBlock (start := 320) (left := 32) (right := 32) incident_320_to_352 incident_352_to_384

private theorem incident_384_to_448 : Block IncidentIndex 384 64 :=
  appendBlock (start := 384) (left := 32) (right := 32) incident_384_to_416 incident_416_to_448

private theorem incident_448_to_512 : Block IncidentIndex 448 64 :=
  appendBlock (start := 448) (left := 32) (right := 32) incident_448_to_480 incident_480_to_512

private theorem incident_512_to_576 : Block IncidentIndex 512 64 :=
  appendBlock (start := 512) (left := 32) (right := 32) incident_512_to_544 incident_544_to_576

private theorem incident_576_to_640 : Block IncidentIndex 576 64 :=
  appendBlock (start := 576) (left := 32) (right := 32) incident_576_to_608 incident_608_to_640

private theorem incident_640_to_704 : Block IncidentIndex 640 64 :=
  appendBlock (start := 640) (left := 32) (right := 32) incident_640_to_672 incident_672_to_704

private theorem incident_704_to_768 : Block IncidentIndex 704 64 :=
  appendBlock (start := 704) (left := 32) (right := 32) incident_704_to_736 incident_736_to_768

private theorem incident_768_to_832 : Block IncidentIndex 768 64 :=
  appendBlock (start := 768) (left := 32) (right := 32) incident_768_to_800 incident_800_to_832

private theorem incident_0_to_128 : Block IncidentIndex 0 128 :=
  appendBlock (start := 0) (left := 64) (right := 64) incident_0_to_64 incident_64_to_128

private theorem incident_128_to_256 : Block IncidentIndex 128 128 :=
  appendBlock (start := 128) (left := 64) (right := 64) incident_128_to_192 incident_192_to_256

private theorem incident_256_to_384 : Block IncidentIndex 256 128 :=
  appendBlock (start := 256) (left := 64) (right := 64) incident_256_to_320 incident_320_to_384

private theorem incident_384_to_512 : Block IncidentIndex 384 128 :=
  appendBlock (start := 384) (left := 64) (right := 64) incident_384_to_448 incident_448_to_512

private theorem incident_512_to_640 : Block IncidentIndex 512 128 :=
  appendBlock (start := 512) (left := 64) (right := 64) incident_512_to_576 incident_576_to_640

private theorem incident_640_to_768 : Block IncidentIndex 640 128 :=
  appendBlock (start := 640) (left := 64) (right := 64) incident_640_to_704 incident_704_to_768

private theorem incident_768_to_855 : Block IncidentIndex 768 87 :=
  appendBlock (start := 768) (left := 64) (right := 23) incident_768_to_832 incident_832_to_855

private theorem incident_0_to_256 : Block IncidentIndex 0 256 :=
  appendBlock (start := 0) (left := 128) (right := 128) incident_0_to_128 incident_128_to_256

private theorem incident_256_to_512 : Block IncidentIndex 256 256 :=
  appendBlock (start := 256) (left := 128) (right := 128) incident_256_to_384 incident_384_to_512

private theorem incident_512_to_768 : Block IncidentIndex 512 256 :=
  appendBlock (start := 512) (left := 128) (right := 128) incident_512_to_640 incident_640_to_768

private theorem incident_0_to_512 : Block IncidentIndex 0 512 :=
  appendBlock (start := 0) (left := 256) (right := 256) incident_0_to_256 incident_256_to_512

private theorem incident_512_to_855 : Block IncidentIndex 512 343 :=
  appendBlock (start := 512) (left := 256) (right := 87) incident_512_to_768 incident_768_to_855

private theorem incident_0_to_855 : Block IncidentIndex 0 855 :=
  appendBlock (start := 0) (left := 512) (right := 343) incident_0_to_512 incident_512_to_855

theorem incident_indices_checked : ∀ i ∈ List.range 855, IncidentIndex i := by
  rw [List.range_eq_range']
  exact incident_0_to_855


private theorem coverage_0 : Block LocalCoverage 0 4 := by decide +kernel

private theorem coverage_4 : Block LocalCoverage 4 4 := by decide +kernel

private theorem coverage_8 : Block LocalCoverage 8 4 := by decide +kernel

private theorem coverage_12 : Block LocalCoverage 12 4 := by decide +kernel

private theorem coverage_16 : Block LocalCoverage 16 4 := by decide +kernel

private theorem coverage_20 : Block LocalCoverage 20 4 := by decide +kernel

private theorem coverage_24 : Block LocalCoverage 24 4 := by decide +kernel

private theorem coverage_28 : Block LocalCoverage 28 4 := by decide +kernel

private theorem coverage_32 : Block LocalCoverage 32 4 := by decide +kernel

private theorem coverage_36 : Block LocalCoverage 36 4 := by decide +kernel

private theorem coverage_40 : Block LocalCoverage 40 4 := by decide +kernel

private theorem coverage_44 : Block LocalCoverage 44 4 := by decide +kernel

private theorem coverage_48 : Block LocalCoverage 48 4 := by decide +kernel

private theorem coverage_52 : Block LocalCoverage 52 4 := by decide +kernel

private theorem coverage_56 : Block LocalCoverage 56 4 := by decide +kernel

private theorem coverage_60 : Block LocalCoverage 60 4 := by decide +kernel

private theorem coverage_64 : Block LocalCoverage 64 4 := by decide +kernel

private theorem coverage_68 : Block LocalCoverage 68 4 := by decide +kernel

private theorem coverage_72 : Block LocalCoverage 72 4 := by decide +kernel

private theorem coverage_76 : Block LocalCoverage 76 4 := by decide +kernel

private theorem coverage_80 : Block LocalCoverage 80 4 := by decide +kernel

private theorem coverage_84 : Block LocalCoverage 84 4 := by decide +kernel

private theorem coverage_88 : Block LocalCoverage 88 4 := by decide +kernel

private theorem coverage_92 : Block LocalCoverage 92 4 := by decide +kernel

private theorem coverage_96 : Block LocalCoverage 96 4 := by decide +kernel

private theorem coverage_100 : Block LocalCoverage 100 4 := by decide +kernel

private theorem coverage_104 : Block LocalCoverage 104 4 := by decide +kernel

private theorem coverage_108 : Block LocalCoverage 108 4 := by decide +kernel

private theorem coverage_112 : Block LocalCoverage 112 4 := by decide +kernel

private theorem coverage_116 : Block LocalCoverage 116 4 := by decide +kernel

private theorem coverage_120 : Block LocalCoverage 120 4 := by decide +kernel

private theorem coverage_124 : Block LocalCoverage 124 4 := by decide +kernel

private theorem coverage_128 : Block LocalCoverage 128 4 := by decide +kernel

private theorem coverage_132 : Block LocalCoverage 132 4 := by decide +kernel

private theorem coverage_136 : Block LocalCoverage 136 4 := by decide +kernel

private theorem coverage_140 : Block LocalCoverage 140 4 := by decide +kernel

private theorem coverage_144 : Block LocalCoverage 144 4 := by decide +kernel

private theorem coverage_148 : Block LocalCoverage 148 4 := by decide +kernel

private theorem coverage_152 : Block LocalCoverage 152 4 := by decide +kernel

private theorem coverage_156 : Block LocalCoverage 156 4 := by decide +kernel

private theorem coverage_160 : Block LocalCoverage 160 4 := by decide +kernel

private theorem coverage_164 : Block LocalCoverage 164 4 := by decide +kernel

private theorem coverage_168 : Block LocalCoverage 168 3 := by decide +kernel

private theorem coverage_0_to_8 : Block LocalCoverage 0 8 :=
  appendBlock (start := 0) (left := 4) (right := 4) coverage_0 coverage_4

private theorem coverage_8_to_16 : Block LocalCoverage 8 8 :=
  appendBlock (start := 8) (left := 4) (right := 4) coverage_8 coverage_12

private theorem coverage_16_to_24 : Block LocalCoverage 16 8 :=
  appendBlock (start := 16) (left := 4) (right := 4) coverage_16 coverage_20

private theorem coverage_24_to_32 : Block LocalCoverage 24 8 :=
  appendBlock (start := 24) (left := 4) (right := 4) coverage_24 coverage_28

private theorem coverage_32_to_40 : Block LocalCoverage 32 8 :=
  appendBlock (start := 32) (left := 4) (right := 4) coverage_32 coverage_36

private theorem coverage_40_to_48 : Block LocalCoverage 40 8 :=
  appendBlock (start := 40) (left := 4) (right := 4) coverage_40 coverage_44

private theorem coverage_48_to_56 : Block LocalCoverage 48 8 :=
  appendBlock (start := 48) (left := 4) (right := 4) coverage_48 coverage_52

private theorem coverage_56_to_64 : Block LocalCoverage 56 8 :=
  appendBlock (start := 56) (left := 4) (right := 4) coverage_56 coverage_60

private theorem coverage_64_to_72 : Block LocalCoverage 64 8 :=
  appendBlock (start := 64) (left := 4) (right := 4) coverage_64 coverage_68

private theorem coverage_72_to_80 : Block LocalCoverage 72 8 :=
  appendBlock (start := 72) (left := 4) (right := 4) coverage_72 coverage_76

private theorem coverage_80_to_88 : Block LocalCoverage 80 8 :=
  appendBlock (start := 80) (left := 4) (right := 4) coverage_80 coverage_84

private theorem coverage_88_to_96 : Block LocalCoverage 88 8 :=
  appendBlock (start := 88) (left := 4) (right := 4) coverage_88 coverage_92

private theorem coverage_96_to_104 : Block LocalCoverage 96 8 :=
  appendBlock (start := 96) (left := 4) (right := 4) coverage_96 coverage_100

private theorem coverage_104_to_112 : Block LocalCoverage 104 8 :=
  appendBlock (start := 104) (left := 4) (right := 4) coverage_104 coverage_108

private theorem coverage_112_to_120 : Block LocalCoverage 112 8 :=
  appendBlock (start := 112) (left := 4) (right := 4) coverage_112 coverage_116

private theorem coverage_120_to_128 : Block LocalCoverage 120 8 :=
  appendBlock (start := 120) (left := 4) (right := 4) coverage_120 coverage_124

private theorem coverage_128_to_136 : Block LocalCoverage 128 8 :=
  appendBlock (start := 128) (left := 4) (right := 4) coverage_128 coverage_132

private theorem coverage_136_to_144 : Block LocalCoverage 136 8 :=
  appendBlock (start := 136) (left := 4) (right := 4) coverage_136 coverage_140

private theorem coverage_144_to_152 : Block LocalCoverage 144 8 :=
  appendBlock (start := 144) (left := 4) (right := 4) coverage_144 coverage_148

private theorem coverage_152_to_160 : Block LocalCoverage 152 8 :=
  appendBlock (start := 152) (left := 4) (right := 4) coverage_152 coverage_156

private theorem coverage_160_to_168 : Block LocalCoverage 160 8 :=
  appendBlock (start := 160) (left := 4) (right := 4) coverage_160 coverage_164

private theorem coverage_0_to_16 : Block LocalCoverage 0 16 :=
  appendBlock (start := 0) (left := 8) (right := 8) coverage_0_to_8 coverage_8_to_16

private theorem coverage_16_to_32 : Block LocalCoverage 16 16 :=
  appendBlock (start := 16) (left := 8) (right := 8) coverage_16_to_24 coverage_24_to_32

private theorem coverage_32_to_48 : Block LocalCoverage 32 16 :=
  appendBlock (start := 32) (left := 8) (right := 8) coverage_32_to_40 coverage_40_to_48

private theorem coverage_48_to_64 : Block LocalCoverage 48 16 :=
  appendBlock (start := 48) (left := 8) (right := 8) coverage_48_to_56 coverage_56_to_64

private theorem coverage_64_to_80 : Block LocalCoverage 64 16 :=
  appendBlock (start := 64) (left := 8) (right := 8) coverage_64_to_72 coverage_72_to_80

private theorem coverage_80_to_96 : Block LocalCoverage 80 16 :=
  appendBlock (start := 80) (left := 8) (right := 8) coverage_80_to_88 coverage_88_to_96

private theorem coverage_96_to_112 : Block LocalCoverage 96 16 :=
  appendBlock (start := 96) (left := 8) (right := 8) coverage_96_to_104 coverage_104_to_112

private theorem coverage_112_to_128 : Block LocalCoverage 112 16 :=
  appendBlock (start := 112) (left := 8) (right := 8) coverage_112_to_120 coverage_120_to_128

private theorem coverage_128_to_144 : Block LocalCoverage 128 16 :=
  appendBlock (start := 128) (left := 8) (right := 8) coverage_128_to_136 coverage_136_to_144

private theorem coverage_144_to_160 : Block LocalCoverage 144 16 :=
  appendBlock (start := 144) (left := 8) (right := 8) coverage_144_to_152 coverage_152_to_160

private theorem coverage_160_to_171 : Block LocalCoverage 160 11 :=
  appendBlock (start := 160) (left := 8) (right := 3) coverage_160_to_168 coverage_168

private theorem coverage_0_to_32 : Block LocalCoverage 0 32 :=
  appendBlock (start := 0) (left := 16) (right := 16) coverage_0_to_16 coverage_16_to_32

private theorem coverage_32_to_64 : Block LocalCoverage 32 32 :=
  appendBlock (start := 32) (left := 16) (right := 16) coverage_32_to_48 coverage_48_to_64

private theorem coverage_64_to_96 : Block LocalCoverage 64 32 :=
  appendBlock (start := 64) (left := 16) (right := 16) coverage_64_to_80 coverage_80_to_96

private theorem coverage_96_to_128 : Block LocalCoverage 96 32 :=
  appendBlock (start := 96) (left := 16) (right := 16) coverage_96_to_112 coverage_112_to_128

private theorem coverage_128_to_160 : Block LocalCoverage 128 32 :=
  appendBlock (start := 128) (left := 16) (right := 16) coverage_128_to_144 coverage_144_to_160

private theorem coverage_0_to_64 : Block LocalCoverage 0 64 :=
  appendBlock (start := 0) (left := 32) (right := 32) coverage_0_to_32 coverage_32_to_64

private theorem coverage_64_to_128 : Block LocalCoverage 64 64 :=
  appendBlock (start := 64) (left := 32) (right := 32) coverage_64_to_96 coverage_96_to_128

private theorem coverage_128_to_171 : Block LocalCoverage 128 43 :=
  appendBlock (start := 128) (left := 32) (right := 11) coverage_128_to_160 coverage_160_to_171

private theorem coverage_0_to_128 : Block LocalCoverage 0 128 :=
  appendBlock (start := 0) (left := 64) (right := 64) coverage_0_to_64 coverage_64_to_128

private theorem coverage_0_to_171 : Block LocalCoverage 0 171 :=
  appendBlock (start := 0) (left := 128) (right := 43) coverage_0_to_128 coverage_128_to_171

theorem local_coverage_checked : ∀ i ∈ List.range 171, LocalCoverage i := by
  rw [List.range_eq_range']
  exact coverage_0_to_171


theorem incident_coverage_checked : ∀ i ∈ List.range 171, IncidentCoverageRow i :=
  fun i h => localCoverage_sound i (local_coverage_checked i h)

theorem incident_rows_checked : ∀ row ∈ Data.incidentRows.toList, IncidentRowCheck row := by
  intro row hr
  obtain ⟨i, hi, heq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hr)
  have hsize : Data.incidentRows.size = 855 := by decide
  have hic : i < 855 := hsize ▸ hi
  have hc := incident_indices_checked i (List.mem_range.mpr hic)
  change IncidentRowCheck Data.incidentRows[i]! at hc
  simpa only [getElem!_pos Data.incidentRows i hi, heq] using hc

theorem attachments_witness : ∀ j : Fin 171, ∀ v ∈ [witness.rods[j]!.u, witness.rods[j]!.v],
    hull witness.meshes[j]! ∩ hull (nodeVertices witness v) =
      hull (nodeFace witness v (if v = witness.rods[j]!.u then witness.rods[j]!.socketU else witness.rods[j]!.socketV)) := by
  intro j v hv
  exact attachment_at_sound (attachments_checked j (List.mem_range.mpr j.isLt) v hv)

theorem incidents_witness : ∀ i : Fin 171, ∀ j : Fin 171, i ≠ j →
    ∀ v ∈ [witness.rods[i]!.u, witness.rods[i]!.v], isEnd witness.rods[j]! v →
      hull witness.meshes[i]! ∩ hull witness.meshes[j]! ⊆ hull (nodeVertices witness v) :=
  incidents_sound incident_rows_checked incident_coverage_checked

end

end PerkelCertificate
