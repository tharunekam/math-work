module
public import EarlyCoverage
public import ReducedExcluded
public import CoverageBase
public section

namespace Erdos132.Coverage.EarlyPolicy

open Erdos132.Coverage.Catalogue Erdos132.Coverage.Early

/-- At six sites the triple join deliberately retains every root outside
the reduced exclusion set, including roots excluded by the larger catalogue. -/
@[expose] def accepted (n : Nat) (i : Id) : Bool :=
  if n = 6 then !(ReducedExcluded.excluded i) else kept i

@[expose] def answers (i : Id) : Prop :=
  (eligible 5 i = true → sites i ≤ 5 →
    ReducedExcluded.excluded i = true ∨ sites i = 5 ∧ accepted 5 i = true) ∧
  (eligible 6 i = true → sites i ≤ 6 →
    ReducedExcluded.excluded i = true ∨ sites i = 6 ∧ accepted 6 i = true)

instance (i : Id) : Decidable (answers i) := by
  unfold answers
  infer_instance

@[expose] def baseId (j : Fin 22) : Id := ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩

theorem base_lookup : ∀ j : Fin 22, sites (baseId j) = 4 ∧
    codes (baseId j) = Base.model j ∧
    (ReducedExcluded.excluded (baseId j) = true ∨ accepted 4 (baseId j) = true) := by decide

set_option maxRecDepth 8192
set_option maxHeartbeats 0


private theorem rows_0_64 : Between (fun i => answers (numbered i)) 0 64 :=
  block (fun i => answers (numbered i)) 0 64 (by decide)

private theorem rows_64_128 : Between (fun i => answers (numbered i)) 64 128 :=
  block (fun i => answers (numbered i)) 64 64 (by decide)

private theorem rows_128_192 : Between (fun i => answers (numbered i)) 128 192 :=
  block (fun i => answers (numbered i)) 128 64 (by decide)

private theorem rows_192_256 : Between (fun i => answers (numbered i)) 192 256 :=
  block (fun i => answers (numbered i)) 192 64 (by decide)

private theorem rows_256_320 : Between (fun i => answers (numbered i)) 256 320 :=
  block (fun i => answers (numbered i)) 256 64 (by decide)

private theorem rows_320_384 : Between (fun i => answers (numbered i)) 320 384 :=
  block (fun i => answers (numbered i)) 320 64 (by decide)

private theorem rows_384_448 : Between (fun i => answers (numbered i)) 384 448 :=
  block (fun i => answers (numbered i)) 384 64 (by decide)

private theorem rows_448_512 : Between (fun i => answers (numbered i)) 448 512 :=
  block (fun i => answers (numbered i)) 448 64 (by decide)

private theorem rows_512_576 : Between (fun i => answers (numbered i)) 512 576 :=
  block (fun i => answers (numbered i)) 512 64 (by decide)

private theorem rows_576_640 : Between (fun i => answers (numbered i)) 576 640 :=
  block (fun i => answers (numbered i)) 576 64 (by decide)

private theorem rows_640_704 : Between (fun i => answers (numbered i)) 640 704 :=
  block (fun i => answers (numbered i)) 640 64 (by decide)

private theorem rows_704_768 : Between (fun i => answers (numbered i)) 704 768 :=
  block (fun i => answers (numbered i)) 704 64 (by decide)

private theorem rows_768_832 : Between (fun i => answers (numbered i)) 768 832 :=
  block (fun i => answers (numbered i)) 768 64 (by decide)

private theorem rows_832_896 : Between (fun i => answers (numbered i)) 832 896 :=
  block (fun i => answers (numbered i)) 832 64 (by decide)

private theorem rows_896_960 : Between (fun i => answers (numbered i)) 896 960 :=
  block (fun i => answers (numbered i)) 896 64 (by decide)

private theorem rows_960_1024 : Between (fun i => answers (numbered i)) 960 1024 :=
  block (fun i => answers (numbered i)) 960 64 (by decide)

private theorem rows_1024_1088 : Between (fun i => answers (numbered i)) 1024 1088 :=
  block (fun i => answers (numbered i)) 1024 64 (by decide)

private theorem rows_1088_1152 : Between (fun i => answers (numbered i)) 1088 1152 :=
  block (fun i => answers (numbered i)) 1088 64 (by decide)

private theorem rows_1152_1216 : Between (fun i => answers (numbered i)) 1152 1216 :=
  block (fun i => answers (numbered i)) 1152 64 (by decide)

private theorem rows_1216_1280 : Between (fun i => answers (numbered i)) 1216 1280 :=
  block (fun i => answers (numbered i)) 1216 64 (by decide)

private theorem rows_1280_1344 : Between (fun i => answers (numbered i)) 1280 1344 :=
  block (fun i => answers (numbered i)) 1280 64 (by decide)

private theorem rows_1344_1408 : Between (fun i => answers (numbered i)) 1344 1408 :=
  block (fun i => answers (numbered i)) 1344 64 (by decide)

private theorem rows_1408_1472 : Between (fun i => answers (numbered i)) 1408 1472 :=
  block (fun i => answers (numbered i)) 1408 64 (by decide)

private theorem rows_1472_1536 : Between (fun i => answers (numbered i)) 1472 1536 :=
  block (fun i => answers (numbered i)) 1472 64 (by decide)

private theorem rows_1536_1600 : Between (fun i => answers (numbered i)) 1536 1600 :=
  block (fun i => answers (numbered i)) 1536 64 (by decide)

private theorem rows_1600_1664 : Between (fun i => answers (numbered i)) 1600 1664 :=
  block (fun i => answers (numbered i)) 1600 64 (by decide)

private theorem rows_1664_1728 : Between (fun i => answers (numbered i)) 1664 1728 :=
  block (fun i => answers (numbered i)) 1664 64 (by decide)

private theorem rows_1728_1792 : Between (fun i => answers (numbered i)) 1728 1792 :=
  block (fun i => answers (numbered i)) 1728 64 (by decide)

private theorem rows_1792_1856 : Between (fun i => answers (numbered i)) 1792 1856 :=
  block (fun i => answers (numbered i)) 1792 64 (by decide)

private theorem rows_1856_1920 : Between (fun i => answers (numbered i)) 1856 1920 :=
  block (fun i => answers (numbered i)) 1856 64 (by decide)

private theorem rows_1920_1984 : Between (fun i => answers (numbered i)) 1920 1984 :=
  block (fun i => answers (numbered i)) 1920 64 (by decide)

private theorem rows_1984_2048 : Between (fun i => answers (numbered i)) 1984 2048 :=
  block (fun i => answers (numbered i)) 1984 64 (by decide)

private theorem rows_2048_2112 : Between (fun i => answers (numbered i)) 2048 2112 :=
  block (fun i => answers (numbered i)) 2048 64 (by decide)

private theorem rows_2112_2176 : Between (fun i => answers (numbered i)) 2112 2176 :=
  block (fun i => answers (numbered i)) 2112 64 (by decide)

private theorem rows_2176_2240 : Between (fun i => answers (numbered i)) 2176 2240 :=
  block (fun i => answers (numbered i)) 2176 64 (by decide)

private theorem rows_2240_2304 : Between (fun i => answers (numbered i)) 2240 2304 :=
  block (fun i => answers (numbered i)) 2240 64 (by decide)

private theorem rows_2304_2368 : Between (fun i => answers (numbered i)) 2304 2368 :=
  block (fun i => answers (numbered i)) 2304 64 (by decide)

private theorem rows_2368_2432 : Between (fun i => answers (numbered i)) 2368 2432 :=
  block (fun i => answers (numbered i)) 2368 64 (by decide)

private theorem rows_2432_2496 : Between (fun i => answers (numbered i)) 2432 2496 :=
  block (fun i => answers (numbered i)) 2432 64 (by decide)

private theorem rows_2496_2560 : Between (fun i => answers (numbered i)) 2496 2560 :=
  block (fun i => answers (numbered i)) 2496 64 (by decide)

private theorem rows_2560_2624 : Between (fun i => answers (numbered i)) 2560 2624 :=
  block (fun i => answers (numbered i)) 2560 64 (by decide)

private theorem rows_2624_2688 : Between (fun i => answers (numbered i)) 2624 2688 :=
  block (fun i => answers (numbered i)) 2624 64 (by decide)

private theorem rows_2688_2752 : Between (fun i => answers (numbered i)) 2688 2752 :=
  block (fun i => answers (numbered i)) 2688 64 (by decide)

private theorem rows_2752_2816 : Between (fun i => answers (numbered i)) 2752 2816 :=
  block (fun i => answers (numbered i)) 2752 64 (by decide)

private theorem rows_2816_2880 : Between (fun i => answers (numbered i)) 2816 2880 :=
  block (fun i => answers (numbered i)) 2816 64 (by decide)

private theorem rows_2880_2944 : Between (fun i => answers (numbered i)) 2880 2944 :=
  block (fun i => answers (numbered i)) 2880 64 (by decide)

private theorem rows_2944_3008 : Between (fun i => answers (numbered i)) 2944 3008 :=
  block (fun i => answers (numbered i)) 2944 64 (by decide)

private theorem rows_3008_3072 : Between (fun i => answers (numbered i)) 3008 3072 :=
  block (fun i => answers (numbered i)) 3008 64 (by decide)

private theorem rows_3072_3136 : Between (fun i => answers (numbered i)) 3072 3136 :=
  block (fun i => answers (numbered i)) 3072 64 (by decide)

private theorem rows_3136_3200 : Between (fun i => answers (numbered i)) 3136 3200 :=
  block (fun i => answers (numbered i)) 3136 64 (by decide)

private theorem rows_3200_3264 : Between (fun i => answers (numbered i)) 3200 3264 :=
  block (fun i => answers (numbered i)) 3200 64 (by decide)

private theorem rows_3264_3328 : Between (fun i => answers (numbered i)) 3264 3328 :=
  block (fun i => answers (numbered i)) 3264 64 (by decide)

private theorem rows_3328_3392 : Between (fun i => answers (numbered i)) 3328 3392 :=
  block (fun i => answers (numbered i)) 3328 64 (by decide)

private theorem rows_3392_3456 : Between (fun i => answers (numbered i)) 3392 3456 :=
  block (fun i => answers (numbered i)) 3392 64 (by decide)

private theorem rows_3456_3520 : Between (fun i => answers (numbered i)) 3456 3520 :=
  block (fun i => answers (numbered i)) 3456 64 (by decide)

private theorem rows_3520_3584 : Between (fun i => answers (numbered i)) 3520 3584 :=
  block (fun i => answers (numbered i)) 3520 64 (by decide)

private theorem rows_3584_3648 : Between (fun i => answers (numbered i)) 3584 3648 :=
  block (fun i => answers (numbered i)) 3584 64 (by decide)

private theorem rows_3648_3712 : Between (fun i => answers (numbered i)) 3648 3712 :=
  block (fun i => answers (numbered i)) 3648 64 (by decide)

private theorem rows_3712_3776 : Between (fun i => answers (numbered i)) 3712 3776 :=
  block (fun i => answers (numbered i)) 3712 64 (by decide)

private theorem rows_3776_3840 : Between (fun i => answers (numbered i)) 3776 3840 :=
  block (fun i => answers (numbered i)) 3776 64 (by decide)

private theorem rows_3840_3904 : Between (fun i => answers (numbered i)) 3840 3904 :=
  block (fun i => answers (numbered i)) 3840 64 (by decide)

private theorem rows_3904_3968 : Between (fun i => answers (numbered i)) 3904 3968 :=
  block (fun i => answers (numbered i)) 3904 64 (by decide)

private theorem rows_3968_4032 : Between (fun i => answers (numbered i)) 3968 4032 :=
  block (fun i => answers (numbered i)) 3968 64 (by decide)

private theorem rows_4032_4096 : Between (fun i => answers (numbered i)) 4032 4096 :=
  block (fun i => answers (numbered i)) 4032 64 (by decide)

private theorem rows_4096_4160 : Between (fun i => answers (numbered i)) 4096 4160 :=
  block (fun i => answers (numbered i)) 4096 64 (by decide)

private theorem rows_4160_4224 : Between (fun i => answers (numbered i)) 4160 4224 :=
  block (fun i => answers (numbered i)) 4160 64 (by decide)

private theorem rows_4224_4288 : Between (fun i => answers (numbered i)) 4224 4288 :=
  block (fun i => answers (numbered i)) 4224 64 (by decide)

private theorem rows_4288_4352 : Between (fun i => answers (numbered i)) 4288 4352 :=
  block (fun i => answers (numbered i)) 4288 64 (by decide)

private theorem rows_4352_4416 : Between (fun i => answers (numbered i)) 4352 4416 :=
  block (fun i => answers (numbered i)) 4352 64 (by decide)

private theorem rows_4416_4480 : Between (fun i => answers (numbered i)) 4416 4480 :=
  block (fun i => answers (numbered i)) 4416 64 (by decide)

private theorem rows_4480_4544 : Between (fun i => answers (numbered i)) 4480 4544 :=
  block (fun i => answers (numbered i)) 4480 64 (by decide)

private theorem rows_4544_4608 : Between (fun i => answers (numbered i)) 4544 4608 :=
  block (fun i => answers (numbered i)) 4544 64 (by decide)

private theorem rows_4608_4672 : Between (fun i => answers (numbered i)) 4608 4672 :=
  block (fun i => answers (numbered i)) 4608 64 (by decide)

private theorem rows_4672_4736 : Between (fun i => answers (numbered i)) 4672 4736 :=
  block (fun i => answers (numbered i)) 4672 64 (by decide)

private theorem rows_4736_4800 : Between (fun i => answers (numbered i)) 4736 4800 :=
  block (fun i => answers (numbered i)) 4736 64 (by decide)

private theorem rows_4800_4864 : Between (fun i => answers (numbered i)) 4800 4864 :=
  block (fun i => answers (numbered i)) 4800 64 (by decide)

private theorem rows_4864_4928 : Between (fun i => answers (numbered i)) 4864 4928 :=
  block (fun i => answers (numbered i)) 4864 64 (by decide)

private theorem rows_4928_4992 : Between (fun i => answers (numbered i)) 4928 4992 :=
  block (fun i => answers (numbered i)) 4928 64 (by decide)

private theorem rows_4992_5056 : Between (fun i => answers (numbered i)) 4992 5056 :=
  block (fun i => answers (numbered i)) 4992 64 (by decide)

private theorem rows_5056_5120 : Between (fun i => answers (numbered i)) 5056 5120 :=
  block (fun i => answers (numbered i)) 5056 64 (by decide)

private theorem rows_5120_5184 : Between (fun i => answers (numbered i)) 5120 5184 :=
  block (fun i => answers (numbered i)) 5120 64 (by decide)

private theorem rows_5184_5248 : Between (fun i => answers (numbered i)) 5184 5248 :=
  block (fun i => answers (numbered i)) 5184 64 (by decide)

private theorem rows_5248_5312 : Between (fun i => answers (numbered i)) 5248 5312 :=
  block (fun i => answers (numbered i)) 5248 64 (by decide)

private theorem rows_5312_5376 : Between (fun i => answers (numbered i)) 5312 5376 :=
  block (fun i => answers (numbered i)) 5312 64 (by decide)

private theorem rows_5376_5440 : Between (fun i => answers (numbered i)) 5376 5440 :=
  block (fun i => answers (numbered i)) 5376 64 (by decide)

private theorem rows_5440_5504 : Between (fun i => answers (numbered i)) 5440 5504 :=
  block (fun i => answers (numbered i)) 5440 64 (by decide)

private theorem rows_5504_5525 : Between (fun i => answers (numbered i)) 5504 5525 :=
  block (fun i => answers (numbered i)) 5504 21 (by decide)

private theorem union_0_128 : Between (fun i => answers (numbered i)) 0 128 := split rows_0_64 rows_64_128

private theorem union_128_256 : Between (fun i => answers (numbered i)) 128 256 := split rows_128_192 rows_192_256

private theorem union_256_384 : Between (fun i => answers (numbered i)) 256 384 := split rows_256_320 rows_320_384

private theorem union_384_512 : Between (fun i => answers (numbered i)) 384 512 := split rows_384_448 rows_448_512

private theorem union_512_640 : Between (fun i => answers (numbered i)) 512 640 := split rows_512_576 rows_576_640

private theorem union_640_768 : Between (fun i => answers (numbered i)) 640 768 := split rows_640_704 rows_704_768

private theorem union_768_896 : Between (fun i => answers (numbered i)) 768 896 := split rows_768_832 rows_832_896

private theorem union_896_1024 : Between (fun i => answers (numbered i)) 896 1024 := split rows_896_960 rows_960_1024

private theorem union_1024_1152 : Between (fun i => answers (numbered i)) 1024 1152 := split rows_1024_1088 rows_1088_1152

private theorem union_1152_1280 : Between (fun i => answers (numbered i)) 1152 1280 := split rows_1152_1216 rows_1216_1280

private theorem union_1280_1408 : Between (fun i => answers (numbered i)) 1280 1408 := split rows_1280_1344 rows_1344_1408

private theorem union_1408_1536 : Between (fun i => answers (numbered i)) 1408 1536 := split rows_1408_1472 rows_1472_1536

private theorem union_1536_1664 : Between (fun i => answers (numbered i)) 1536 1664 := split rows_1536_1600 rows_1600_1664

private theorem union_1664_1792 : Between (fun i => answers (numbered i)) 1664 1792 := split rows_1664_1728 rows_1728_1792

private theorem union_1792_1920 : Between (fun i => answers (numbered i)) 1792 1920 := split rows_1792_1856 rows_1856_1920

private theorem union_1920_2048 : Between (fun i => answers (numbered i)) 1920 2048 := split rows_1920_1984 rows_1984_2048

private theorem union_2048_2176 : Between (fun i => answers (numbered i)) 2048 2176 := split rows_2048_2112 rows_2112_2176

private theorem union_2176_2304 : Between (fun i => answers (numbered i)) 2176 2304 := split rows_2176_2240 rows_2240_2304

private theorem union_2304_2432 : Between (fun i => answers (numbered i)) 2304 2432 := split rows_2304_2368 rows_2368_2432

private theorem union_2432_2560 : Between (fun i => answers (numbered i)) 2432 2560 := split rows_2432_2496 rows_2496_2560

private theorem union_2560_2688 : Between (fun i => answers (numbered i)) 2560 2688 := split rows_2560_2624 rows_2624_2688

private theorem union_2688_2816 : Between (fun i => answers (numbered i)) 2688 2816 := split rows_2688_2752 rows_2752_2816

private theorem union_2816_2944 : Between (fun i => answers (numbered i)) 2816 2944 := split rows_2816_2880 rows_2880_2944

private theorem union_2944_3072 : Between (fun i => answers (numbered i)) 2944 3072 := split rows_2944_3008 rows_3008_3072

private theorem union_3072_3200 : Between (fun i => answers (numbered i)) 3072 3200 := split rows_3072_3136 rows_3136_3200

private theorem union_3200_3328 : Between (fun i => answers (numbered i)) 3200 3328 := split rows_3200_3264 rows_3264_3328

private theorem union_3328_3456 : Between (fun i => answers (numbered i)) 3328 3456 := split rows_3328_3392 rows_3392_3456

private theorem union_3456_3584 : Between (fun i => answers (numbered i)) 3456 3584 := split rows_3456_3520 rows_3520_3584

private theorem union_3584_3712 : Between (fun i => answers (numbered i)) 3584 3712 := split rows_3584_3648 rows_3648_3712

private theorem union_3712_3840 : Between (fun i => answers (numbered i)) 3712 3840 := split rows_3712_3776 rows_3776_3840

private theorem union_3840_3968 : Between (fun i => answers (numbered i)) 3840 3968 := split rows_3840_3904 rows_3904_3968

private theorem union_3968_4096 : Between (fun i => answers (numbered i)) 3968 4096 := split rows_3968_4032 rows_4032_4096

private theorem union_4096_4224 : Between (fun i => answers (numbered i)) 4096 4224 := split rows_4096_4160 rows_4160_4224

private theorem union_4224_4352 : Between (fun i => answers (numbered i)) 4224 4352 := split rows_4224_4288 rows_4288_4352

private theorem union_4352_4480 : Between (fun i => answers (numbered i)) 4352 4480 := split rows_4352_4416 rows_4416_4480

private theorem union_4480_4608 : Between (fun i => answers (numbered i)) 4480 4608 := split rows_4480_4544 rows_4544_4608

private theorem union_4608_4736 : Between (fun i => answers (numbered i)) 4608 4736 := split rows_4608_4672 rows_4672_4736

private theorem union_4736_4864 : Between (fun i => answers (numbered i)) 4736 4864 := split rows_4736_4800 rows_4800_4864

private theorem union_4864_4992 : Between (fun i => answers (numbered i)) 4864 4992 := split rows_4864_4928 rows_4928_4992

private theorem union_4992_5120 : Between (fun i => answers (numbered i)) 4992 5120 := split rows_4992_5056 rows_5056_5120

private theorem union_5120_5248 : Between (fun i => answers (numbered i)) 5120 5248 := split rows_5120_5184 rows_5184_5248

private theorem union_5248_5376 : Between (fun i => answers (numbered i)) 5248 5376 := split rows_5248_5312 rows_5312_5376

private theorem union_5376_5504 : Between (fun i => answers (numbered i)) 5376 5504 := split rows_5376_5440 rows_5440_5504

private theorem union_0_256 : Between (fun i => answers (numbered i)) 0 256 := split union_0_128 union_128_256

private theorem union_256_512 : Between (fun i => answers (numbered i)) 256 512 := split union_256_384 union_384_512

private theorem union_512_768 : Between (fun i => answers (numbered i)) 512 768 := split union_512_640 union_640_768

private theorem union_768_1024 : Between (fun i => answers (numbered i)) 768 1024 := split union_768_896 union_896_1024

private theorem union_1024_1280 : Between (fun i => answers (numbered i)) 1024 1280 := split union_1024_1152 union_1152_1280

private theorem union_1280_1536 : Between (fun i => answers (numbered i)) 1280 1536 := split union_1280_1408 union_1408_1536

private theorem union_1536_1792 : Between (fun i => answers (numbered i)) 1536 1792 := split union_1536_1664 union_1664_1792

private theorem union_1792_2048 : Between (fun i => answers (numbered i)) 1792 2048 := split union_1792_1920 union_1920_2048

private theorem union_2048_2304 : Between (fun i => answers (numbered i)) 2048 2304 := split union_2048_2176 union_2176_2304

private theorem union_2304_2560 : Between (fun i => answers (numbered i)) 2304 2560 := split union_2304_2432 union_2432_2560

private theorem union_2560_2816 : Between (fun i => answers (numbered i)) 2560 2816 := split union_2560_2688 union_2688_2816

private theorem union_2816_3072 : Between (fun i => answers (numbered i)) 2816 3072 := split union_2816_2944 union_2944_3072

private theorem union_3072_3328 : Between (fun i => answers (numbered i)) 3072 3328 := split union_3072_3200 union_3200_3328

private theorem union_3328_3584 : Between (fun i => answers (numbered i)) 3328 3584 := split union_3328_3456 union_3456_3584

private theorem union_3584_3840 : Between (fun i => answers (numbered i)) 3584 3840 := split union_3584_3712 union_3712_3840

private theorem union_3840_4096 : Between (fun i => answers (numbered i)) 3840 4096 := split union_3840_3968 union_3968_4096

private theorem union_4096_4352 : Between (fun i => answers (numbered i)) 4096 4352 := split union_4096_4224 union_4224_4352

private theorem union_4352_4608 : Between (fun i => answers (numbered i)) 4352 4608 := split union_4352_4480 union_4480_4608

private theorem union_4608_4864 : Between (fun i => answers (numbered i)) 4608 4864 := split union_4608_4736 union_4736_4864

private theorem union_4864_5120 : Between (fun i => answers (numbered i)) 4864 5120 := split union_4864_4992 union_4992_5120

private theorem union_5120_5376 : Between (fun i => answers (numbered i)) 5120 5376 := split union_5120_5248 union_5248_5376

private theorem union_5376_5525 : Between (fun i => answers (numbered i)) 5376 5525 := split union_5376_5504 rows_5504_5525

private theorem union_0_512 : Between (fun i => answers (numbered i)) 0 512 := split union_0_256 union_256_512

private theorem union_512_1024 : Between (fun i => answers (numbered i)) 512 1024 := split union_512_768 union_768_1024

private theorem union_1024_1536 : Between (fun i => answers (numbered i)) 1024 1536 := split union_1024_1280 union_1280_1536

private theorem union_1536_2048 : Between (fun i => answers (numbered i)) 1536 2048 := split union_1536_1792 union_1792_2048

private theorem union_2048_2560 : Between (fun i => answers (numbered i)) 2048 2560 := split union_2048_2304 union_2304_2560

private theorem union_2560_3072 : Between (fun i => answers (numbered i)) 2560 3072 := split union_2560_2816 union_2816_3072

private theorem union_3072_3584 : Between (fun i => answers (numbered i)) 3072 3584 := split union_3072_3328 union_3328_3584

private theorem union_3584_4096 : Between (fun i => answers (numbered i)) 3584 4096 := split union_3584_3840 union_3840_4096

private theorem union_4096_4608 : Between (fun i => answers (numbered i)) 4096 4608 := split union_4096_4352 union_4352_4608

private theorem union_4608_5120 : Between (fun i => answers (numbered i)) 4608 5120 := split union_4608_4864 union_4864_5120

private theorem union_5120_5525 : Between (fun i => answers (numbered i)) 5120 5525 := split union_5120_5376 union_5376_5525

private theorem union_0_1024 : Between (fun i => answers (numbered i)) 0 1024 := split union_0_512 union_512_1024

private theorem union_1024_2048 : Between (fun i => answers (numbered i)) 1024 2048 := split union_1024_1536 union_1536_2048

private theorem union_2048_3072 : Between (fun i => answers (numbered i)) 2048 3072 := split union_2048_2560 union_2560_3072

private theorem union_3072_4096 : Between (fun i => answers (numbered i)) 3072 4096 := split union_3072_3584 union_3584_4096

private theorem union_4096_5120 : Between (fun i => answers (numbered i)) 4096 5120 := split union_4096_4608 union_4608_5120

private theorem union_0_2048 : Between (fun i => answers (numbered i)) 0 2048 := split union_0_1024 union_1024_2048

private theorem union_2048_4096 : Between (fun i => answers (numbered i)) 2048 4096 := split union_2048_3072 union_3072_4096

private theorem union_4096_5525 : Between (fun i => answers (numbered i)) 4096 5525 := split union_4096_5120 union_5120_5525

private theorem union_0_4096 : Between (fun i => answers (numbered i)) 0 4096 := split union_0_2048 union_2048_4096

private theorem union_0_5525 : Between (fun i => answers (numbered i)) 0 5525 := split union_0_4096 union_4096_5525

theorem all_answers (i : Id) : answers i := by
  have h := union_0_5525 i.val (Nat.zero_le _) i.isLt
  simpa only [numbered_val] using h

end Erdos132.Coverage.EarlyPolicy

#print axioms Erdos132.Coverage.EarlyPolicy.base_lookup
#print axioms Erdos132.Coverage.EarlyPolicy.all_answers
