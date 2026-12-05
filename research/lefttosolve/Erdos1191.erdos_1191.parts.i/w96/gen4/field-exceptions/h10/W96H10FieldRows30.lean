import W96H10FieldData

/-! Checked rows of the H10 exceptional-pair table. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def pair30 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 30

private theorem pair30_0_128 : BlockTrue pair30 0 128 :=
  block_of_all pair30 0 128 (by decide +kernel)

private theorem pair30_128_256 : BlockTrue pair30 128 256 :=
  block_of_all pair30 128 128 (by decide +kernel)

private theorem pair30_256_384 : BlockTrue pair30 256 384 :=
  block_of_all pair30 256 128 (by decide +kernel)

private theorem pair30_384_512 : BlockTrue pair30 384 512 :=
  block_of_all pair30 384 128 (by decide +kernel)

private theorem pair30_512_640 : BlockTrue pair30 512 640 :=
  block_of_all pair30 512 128 (by decide +kernel)

private theorem pair30_640_768 : BlockTrue pair30 640 768 :=
  block_of_all pair30 640 128 (by decide +kernel)

private theorem pair30_768_896 : BlockTrue pair30 768 896 :=
  block_of_all pair30 768 128 (by decide +kernel)

private theorem pair30_896_1024 : BlockTrue pair30 896 1024 :=
  block_of_all pair30 896 128 (by decide +kernel)

private theorem pair30_1024_1025 : BlockTrue pair30 1024 1025 :=
  block_of_all pair30 1024 1 (by decide +kernel)

theorem pair30_all : BlockTrue pair30 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair30_0_128 pair30_128_256) (join_blocks pair30_256_384 pair30_384_512)) (join_blocks (join_blocks pair30_512_640 pair30_640_768) (join_blocks pair30_768_896 pair30_896_1024))) pair30_1024_1025)

def pair31 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 31

private theorem pair31_0_128 : BlockTrue pair31 0 128 :=
  block_of_all pair31 0 128 (by decide +kernel)

private theorem pair31_128_256 : BlockTrue pair31 128 256 :=
  block_of_all pair31 128 128 (by decide +kernel)

private theorem pair31_256_384 : BlockTrue pair31 256 384 :=
  block_of_all pair31 256 128 (by decide +kernel)

private theorem pair31_384_512 : BlockTrue pair31 384 512 :=
  block_of_all pair31 384 128 (by decide +kernel)

private theorem pair31_512_640 : BlockTrue pair31 512 640 :=
  block_of_all pair31 512 128 (by decide +kernel)

private theorem pair31_640_768 : BlockTrue pair31 640 768 :=
  block_of_all pair31 640 128 (by decide +kernel)

private theorem pair31_768_896 : BlockTrue pair31 768 896 :=
  block_of_all pair31 768 128 (by decide +kernel)

private theorem pair31_896_1024 : BlockTrue pair31 896 1024 :=
  block_of_all pair31 896 128 (by decide +kernel)

private theorem pair31_1024_1025 : BlockTrue pair31 1024 1025 :=
  block_of_all pair31 1024 1 (by decide +kernel)

theorem pair31_all : BlockTrue pair31 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair31_0_128 pair31_128_256) (join_blocks pair31_256_384 pair31_384_512)) (join_blocks (join_blocks pair31_512_640 pair31_640_768) (join_blocks pair31_768_896 pair31_896_1024))) pair31_1024_1025)

def pair32 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 32

private theorem pair32_0_128 : BlockTrue pair32 0 128 :=
  block_of_all pair32 0 128 (by decide +kernel)

private theorem pair32_128_256 : BlockTrue pair32 128 256 :=
  block_of_all pair32 128 128 (by decide +kernel)

private theorem pair32_256_384 : BlockTrue pair32 256 384 :=
  block_of_all pair32 256 128 (by decide +kernel)

private theorem pair32_384_512 : BlockTrue pair32 384 512 :=
  block_of_all pair32 384 128 (by decide +kernel)

private theorem pair32_512_640 : BlockTrue pair32 512 640 :=
  block_of_all pair32 512 128 (by decide +kernel)

private theorem pair32_640_768 : BlockTrue pair32 640 768 :=
  block_of_all pair32 640 128 (by decide +kernel)

private theorem pair32_768_896 : BlockTrue pair32 768 896 :=
  block_of_all pair32 768 128 (by decide +kernel)

private theorem pair32_896_1024 : BlockTrue pair32 896 1024 :=
  block_of_all pair32 896 128 (by decide +kernel)

private theorem pair32_1024_1025 : BlockTrue pair32 1024 1025 :=
  block_of_all pair32 1024 1 (by decide +kernel)

theorem pair32_all : BlockTrue pair32 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair32_0_128 pair32_128_256) (join_blocks pair32_256_384 pair32_384_512)) (join_blocks (join_blocks pair32_512_640 pair32_640_768) (join_blocks pair32_768_896 pair32_896_1024))) pair32_1024_1025)

def pair33 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 33

private theorem pair33_0_128 : BlockTrue pair33 0 128 :=
  block_of_all pair33 0 128 (by decide +kernel)

private theorem pair33_128_256 : BlockTrue pair33 128 256 :=
  block_of_all pair33 128 128 (by decide +kernel)

private theorem pair33_256_384 : BlockTrue pair33 256 384 :=
  block_of_all pair33 256 128 (by decide +kernel)

private theorem pair33_384_512 : BlockTrue pair33 384 512 :=
  block_of_all pair33 384 128 (by decide +kernel)

private theorem pair33_512_640 : BlockTrue pair33 512 640 :=
  block_of_all pair33 512 128 (by decide +kernel)

private theorem pair33_640_768 : BlockTrue pair33 640 768 :=
  block_of_all pair33 640 128 (by decide +kernel)

private theorem pair33_768_896 : BlockTrue pair33 768 896 :=
  block_of_all pair33 768 128 (by decide +kernel)

private theorem pair33_896_1024 : BlockTrue pair33 896 1024 :=
  block_of_all pair33 896 128 (by decide +kernel)

private theorem pair33_1024_1025 : BlockTrue pair33 1024 1025 :=
  block_of_all pair33 1024 1 (by decide +kernel)

theorem pair33_all : BlockTrue pair33 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair33_0_128 pair33_128_256) (join_blocks pair33_256_384 pair33_384_512)) (join_blocks (join_blocks pair33_512_640 pair33_640_768) (join_blocks pair33_768_896 pair33_896_1024))) pair33_1024_1025)

end W96H10FieldFull
