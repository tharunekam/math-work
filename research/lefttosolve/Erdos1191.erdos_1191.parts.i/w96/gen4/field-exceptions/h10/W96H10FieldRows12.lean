import W96H10FieldData

/-! Checked rows of the H10 exceptional-pair table. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def pair12 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 12

private theorem pair12_0_128 : BlockTrue pair12 0 128 :=
  block_of_all pair12 0 128 (by decide +kernel)

private theorem pair12_128_256 : BlockTrue pair12 128 256 :=
  block_of_all pair12 128 128 (by decide +kernel)

private theorem pair12_256_384 : BlockTrue pair12 256 384 :=
  block_of_all pair12 256 128 (by decide +kernel)

private theorem pair12_384_512 : BlockTrue pair12 384 512 :=
  block_of_all pair12 384 128 (by decide +kernel)

private theorem pair12_512_640 : BlockTrue pair12 512 640 :=
  block_of_all pair12 512 128 (by decide +kernel)

private theorem pair12_640_768 : BlockTrue pair12 640 768 :=
  block_of_all pair12 640 128 (by decide +kernel)

private theorem pair12_768_896 : BlockTrue pair12 768 896 :=
  block_of_all pair12 768 128 (by decide +kernel)

private theorem pair12_896_1024 : BlockTrue pair12 896 1024 :=
  block_of_all pair12 896 128 (by decide +kernel)

private theorem pair12_1024_1025 : BlockTrue pair12 1024 1025 :=
  block_of_all pair12 1024 1 (by decide +kernel)

theorem pair12_all : BlockTrue pair12 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair12_0_128 pair12_128_256) (join_blocks pair12_256_384 pair12_384_512)) (join_blocks (join_blocks pair12_512_640 pair12_640_768) (join_blocks pair12_768_896 pair12_896_1024))) pair12_1024_1025)

def pair13 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 13

private theorem pair13_0_128 : BlockTrue pair13 0 128 :=
  block_of_all pair13 0 128 (by decide +kernel)

private theorem pair13_128_256 : BlockTrue pair13 128 256 :=
  block_of_all pair13 128 128 (by decide +kernel)

private theorem pair13_256_384 : BlockTrue pair13 256 384 :=
  block_of_all pair13 256 128 (by decide +kernel)

private theorem pair13_384_512 : BlockTrue pair13 384 512 :=
  block_of_all pair13 384 128 (by decide +kernel)

private theorem pair13_512_640 : BlockTrue pair13 512 640 :=
  block_of_all pair13 512 128 (by decide +kernel)

private theorem pair13_640_768 : BlockTrue pair13 640 768 :=
  block_of_all pair13 640 128 (by decide +kernel)

private theorem pair13_768_896 : BlockTrue pair13 768 896 :=
  block_of_all pair13 768 128 (by decide +kernel)

private theorem pair13_896_1024 : BlockTrue pair13 896 1024 :=
  block_of_all pair13 896 128 (by decide +kernel)

private theorem pair13_1024_1025 : BlockTrue pair13 1024 1025 :=
  block_of_all pair13 1024 1 (by decide +kernel)

theorem pair13_all : BlockTrue pair13 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair13_0_128 pair13_128_256) (join_blocks pair13_256_384 pair13_384_512)) (join_blocks (join_blocks pair13_512_640 pair13_640_768) (join_blocks pair13_768_896 pair13_896_1024))) pair13_1024_1025)

def pair14 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 14

private theorem pair14_0_128 : BlockTrue pair14 0 128 :=
  block_of_all pair14 0 128 (by decide +kernel)

private theorem pair14_128_256 : BlockTrue pair14 128 256 :=
  block_of_all pair14 128 128 (by decide +kernel)

private theorem pair14_256_384 : BlockTrue pair14 256 384 :=
  block_of_all pair14 256 128 (by decide +kernel)

private theorem pair14_384_512 : BlockTrue pair14 384 512 :=
  block_of_all pair14 384 128 (by decide +kernel)

private theorem pair14_512_640 : BlockTrue pair14 512 640 :=
  block_of_all pair14 512 128 (by decide +kernel)

private theorem pair14_640_768 : BlockTrue pair14 640 768 :=
  block_of_all pair14 640 128 (by decide +kernel)

private theorem pair14_768_896 : BlockTrue pair14 768 896 :=
  block_of_all pair14 768 128 (by decide +kernel)

private theorem pair14_896_1024 : BlockTrue pair14 896 1024 :=
  block_of_all pair14 896 128 (by decide +kernel)

private theorem pair14_1024_1025 : BlockTrue pair14 1024 1025 :=
  block_of_all pair14 1024 1 (by decide +kernel)

theorem pair14_all : BlockTrue pair14 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair14_0_128 pair14_128_256) (join_blocks pair14_256_384 pair14_384_512)) (join_blocks (join_blocks pair14_512_640 pair14_640_768) (join_blocks pair14_768_896 pair14_896_1024))) pair14_1024_1025)

def pair15 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 15

private theorem pair15_0_128 : BlockTrue pair15 0 128 :=
  block_of_all pair15 0 128 (by decide +kernel)

private theorem pair15_128_256 : BlockTrue pair15 128 256 :=
  block_of_all pair15 128 128 (by decide +kernel)

private theorem pair15_256_384 : BlockTrue pair15 256 384 :=
  block_of_all pair15 256 128 (by decide +kernel)

private theorem pair15_384_512 : BlockTrue pair15 384 512 :=
  block_of_all pair15 384 128 (by decide +kernel)

private theorem pair15_512_640 : BlockTrue pair15 512 640 :=
  block_of_all pair15 512 128 (by decide +kernel)

private theorem pair15_640_768 : BlockTrue pair15 640 768 :=
  block_of_all pair15 640 128 (by decide +kernel)

private theorem pair15_768_896 : BlockTrue pair15 768 896 :=
  block_of_all pair15 768 128 (by decide +kernel)

private theorem pair15_896_1024 : BlockTrue pair15 896 1024 :=
  block_of_all pair15 896 128 (by decide +kernel)

private theorem pair15_1024_1025 : BlockTrue pair15 1024 1025 :=
  block_of_all pair15 1024 1 (by decide +kernel)

theorem pair15_all : BlockTrue pair15 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair15_0_128 pair15_128_256) (join_blocks pair15_256_384 pair15_384_512)) (join_blocks (join_blocks pair15_512_640 pair15_640_768) (join_blocks pair15_768_896 pair15_896_1024))) pair15_1024_1025)

def pair16 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 16

private theorem pair16_0_128 : BlockTrue pair16 0 128 :=
  block_of_all pair16 0 128 (by decide +kernel)

private theorem pair16_128_256 : BlockTrue pair16 128 256 :=
  block_of_all pair16 128 128 (by decide +kernel)

private theorem pair16_256_384 : BlockTrue pair16 256 384 :=
  block_of_all pair16 256 128 (by decide +kernel)

private theorem pair16_384_512 : BlockTrue pair16 384 512 :=
  block_of_all pair16 384 128 (by decide +kernel)

private theorem pair16_512_640 : BlockTrue pair16 512 640 :=
  block_of_all pair16 512 128 (by decide +kernel)

private theorem pair16_640_768 : BlockTrue pair16 640 768 :=
  block_of_all pair16 640 128 (by decide +kernel)

private theorem pair16_768_896 : BlockTrue pair16 768 896 :=
  block_of_all pair16 768 128 (by decide +kernel)

private theorem pair16_896_1024 : BlockTrue pair16 896 1024 :=
  block_of_all pair16 896 128 (by decide +kernel)

private theorem pair16_1024_1025 : BlockTrue pair16 1024 1025 :=
  block_of_all pair16 1024 1 (by decide +kernel)

theorem pair16_all : BlockTrue pair16 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair16_0_128 pair16_128_256) (join_blocks pair16_256_384 pair16_384_512)) (join_blocks (join_blocks pair16_512_640 pair16_640_768) (join_blocks pair16_768_896 pair16_896_1024))) pair16_1024_1025)

def pair17 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 17

private theorem pair17_0_128 : BlockTrue pair17 0 128 :=
  block_of_all pair17 0 128 (by decide +kernel)

private theorem pair17_128_256 : BlockTrue pair17 128 256 :=
  block_of_all pair17 128 128 (by decide +kernel)

private theorem pair17_256_384 : BlockTrue pair17 256 384 :=
  block_of_all pair17 256 128 (by decide +kernel)

private theorem pair17_384_512 : BlockTrue pair17 384 512 :=
  block_of_all pair17 384 128 (by decide +kernel)

private theorem pair17_512_640 : BlockTrue pair17 512 640 :=
  block_of_all pair17 512 128 (by decide +kernel)

private theorem pair17_640_768 : BlockTrue pair17 640 768 :=
  block_of_all pair17 640 128 (by decide +kernel)

private theorem pair17_768_896 : BlockTrue pair17 768 896 :=
  block_of_all pair17 768 128 (by decide +kernel)

private theorem pair17_896_1024 : BlockTrue pair17 896 1024 :=
  block_of_all pair17 896 128 (by decide +kernel)

private theorem pair17_1024_1025 : BlockTrue pair17 1024 1025 :=
  block_of_all pair17 1024 1 (by decide +kernel)

theorem pair17_all : BlockTrue pair17 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair17_0_128 pair17_128_256) (join_blocks pair17_256_384 pair17_384_512)) (join_blocks (join_blocks pair17_512_640 pair17_640_768) (join_blocks pair17_768_896 pair17_896_1024))) pair17_1024_1025)

end W96H10FieldFull
