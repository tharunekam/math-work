import W96H10FieldData

/-! Checked rows of the H10 exceptional-pair table. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def pair0 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 0

private theorem pair0_0_128 : BlockTrue pair0 0 128 :=
  block_of_all pair0 0 128 (by decide +kernel)

private theorem pair0_128_256 : BlockTrue pair0 128 256 :=
  block_of_all pair0 128 128 (by decide +kernel)

private theorem pair0_256_384 : BlockTrue pair0 256 384 :=
  block_of_all pair0 256 128 (by decide +kernel)

private theorem pair0_384_512 : BlockTrue pair0 384 512 :=
  block_of_all pair0 384 128 (by decide +kernel)

private theorem pair0_512_640 : BlockTrue pair0 512 640 :=
  block_of_all pair0 512 128 (by decide +kernel)

private theorem pair0_640_768 : BlockTrue pair0 640 768 :=
  block_of_all pair0 640 128 (by decide +kernel)

private theorem pair0_768_896 : BlockTrue pair0 768 896 :=
  block_of_all pair0 768 128 (by decide +kernel)

private theorem pair0_896_1024 : BlockTrue pair0 896 1024 :=
  block_of_all pair0 896 128 (by decide +kernel)

private theorem pair0_1024_1025 : BlockTrue pair0 1024 1025 :=
  block_of_all pair0 1024 1 (by decide +kernel)

theorem pair0_all : BlockTrue pair0 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair0_0_128 pair0_128_256) (join_blocks pair0_256_384 pair0_384_512)) (join_blocks (join_blocks pair0_512_640 pair0_640_768) (join_blocks pair0_768_896 pair0_896_1024))) pair0_1024_1025)

def pair1 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 1

private theorem pair1_0_128 : BlockTrue pair1 0 128 :=
  block_of_all pair1 0 128 (by decide +kernel)

private theorem pair1_128_256 : BlockTrue pair1 128 256 :=
  block_of_all pair1 128 128 (by decide +kernel)

private theorem pair1_256_384 : BlockTrue pair1 256 384 :=
  block_of_all pair1 256 128 (by decide +kernel)

private theorem pair1_384_512 : BlockTrue pair1 384 512 :=
  block_of_all pair1 384 128 (by decide +kernel)

private theorem pair1_512_640 : BlockTrue pair1 512 640 :=
  block_of_all pair1 512 128 (by decide +kernel)

private theorem pair1_640_768 : BlockTrue pair1 640 768 :=
  block_of_all pair1 640 128 (by decide +kernel)

private theorem pair1_768_896 : BlockTrue pair1 768 896 :=
  block_of_all pair1 768 128 (by decide +kernel)

private theorem pair1_896_1024 : BlockTrue pair1 896 1024 :=
  block_of_all pair1 896 128 (by decide +kernel)

private theorem pair1_1024_1025 : BlockTrue pair1 1024 1025 :=
  block_of_all pair1 1024 1 (by decide +kernel)

theorem pair1_all : BlockTrue pair1 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair1_0_128 pair1_128_256) (join_blocks pair1_256_384 pair1_384_512)) (join_blocks (join_blocks pair1_512_640 pair1_640_768) (join_blocks pair1_768_896 pair1_896_1024))) pair1_1024_1025)

def pair2 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 2

private theorem pair2_0_128 : BlockTrue pair2 0 128 :=
  block_of_all pair2 0 128 (by decide +kernel)

private theorem pair2_128_256 : BlockTrue pair2 128 256 :=
  block_of_all pair2 128 128 (by decide +kernel)

private theorem pair2_256_384 : BlockTrue pair2 256 384 :=
  block_of_all pair2 256 128 (by decide +kernel)

private theorem pair2_384_512 : BlockTrue pair2 384 512 :=
  block_of_all pair2 384 128 (by decide +kernel)

private theorem pair2_512_640 : BlockTrue pair2 512 640 :=
  block_of_all pair2 512 128 (by decide +kernel)

private theorem pair2_640_768 : BlockTrue pair2 640 768 :=
  block_of_all pair2 640 128 (by decide +kernel)

private theorem pair2_768_896 : BlockTrue pair2 768 896 :=
  block_of_all pair2 768 128 (by decide +kernel)

private theorem pair2_896_1024 : BlockTrue pair2 896 1024 :=
  block_of_all pair2 896 128 (by decide +kernel)

private theorem pair2_1024_1025 : BlockTrue pair2 1024 1025 :=
  block_of_all pair2 1024 1 (by decide +kernel)

theorem pair2_all : BlockTrue pair2 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair2_0_128 pair2_128_256) (join_blocks pair2_256_384 pair2_384_512)) (join_blocks (join_blocks pair2_512_640 pair2_640_768) (join_blocks pair2_768_896 pair2_896_1024))) pair2_1024_1025)

def pair3 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 3

private theorem pair3_0_128 : BlockTrue pair3 0 128 :=
  block_of_all pair3 0 128 (by decide +kernel)

private theorem pair3_128_256 : BlockTrue pair3 128 256 :=
  block_of_all pair3 128 128 (by decide +kernel)

private theorem pair3_256_384 : BlockTrue pair3 256 384 :=
  block_of_all pair3 256 128 (by decide +kernel)

private theorem pair3_384_512 : BlockTrue pair3 384 512 :=
  block_of_all pair3 384 128 (by decide +kernel)

private theorem pair3_512_640 : BlockTrue pair3 512 640 :=
  block_of_all pair3 512 128 (by decide +kernel)

private theorem pair3_640_768 : BlockTrue pair3 640 768 :=
  block_of_all pair3 640 128 (by decide +kernel)

private theorem pair3_768_896 : BlockTrue pair3 768 896 :=
  block_of_all pair3 768 128 (by decide +kernel)

private theorem pair3_896_1024 : BlockTrue pair3 896 1024 :=
  block_of_all pair3 896 128 (by decide +kernel)

private theorem pair3_1024_1025 : BlockTrue pair3 1024 1025 :=
  block_of_all pair3 1024 1 (by decide +kernel)

theorem pair3_all : BlockTrue pair3 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair3_0_128 pair3_128_256) (join_blocks pair3_256_384 pair3_384_512)) (join_blocks (join_blocks pair3_512_640 pair3_640_768) (join_blocks pair3_768_896 pair3_896_1024))) pair3_1024_1025)

def pair4 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 4

private theorem pair4_0_128 : BlockTrue pair4 0 128 :=
  block_of_all pair4 0 128 (by decide +kernel)

private theorem pair4_128_256 : BlockTrue pair4 128 256 :=
  block_of_all pair4 128 128 (by decide +kernel)

private theorem pair4_256_384 : BlockTrue pair4 256 384 :=
  block_of_all pair4 256 128 (by decide +kernel)

private theorem pair4_384_512 : BlockTrue pair4 384 512 :=
  block_of_all pair4 384 128 (by decide +kernel)

private theorem pair4_512_640 : BlockTrue pair4 512 640 :=
  block_of_all pair4 512 128 (by decide +kernel)

private theorem pair4_640_768 : BlockTrue pair4 640 768 :=
  block_of_all pair4 640 128 (by decide +kernel)

private theorem pair4_768_896 : BlockTrue pair4 768 896 :=
  block_of_all pair4 768 128 (by decide +kernel)

private theorem pair4_896_1024 : BlockTrue pair4 896 1024 :=
  block_of_all pair4 896 128 (by decide +kernel)

private theorem pair4_1024_1025 : BlockTrue pair4 1024 1025 :=
  block_of_all pair4 1024 1 (by decide +kernel)

theorem pair4_all : BlockTrue pair4 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair4_0_128 pair4_128_256) (join_blocks pair4_256_384 pair4_384_512)) (join_blocks (join_blocks pair4_512_640 pair4_640_768) (join_blocks pair4_768_896 pair4_896_1024))) pair4_1024_1025)

def pair5 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 5

private theorem pair5_0_128 : BlockTrue pair5 0 128 :=
  block_of_all pair5 0 128 (by decide +kernel)

private theorem pair5_128_256 : BlockTrue pair5 128 256 :=
  block_of_all pair5 128 128 (by decide +kernel)

private theorem pair5_256_384 : BlockTrue pair5 256 384 :=
  block_of_all pair5 256 128 (by decide +kernel)

private theorem pair5_384_512 : BlockTrue pair5 384 512 :=
  block_of_all pair5 384 128 (by decide +kernel)

private theorem pair5_512_640 : BlockTrue pair5 512 640 :=
  block_of_all pair5 512 128 (by decide +kernel)

private theorem pair5_640_768 : BlockTrue pair5 640 768 :=
  block_of_all pair5 640 128 (by decide +kernel)

private theorem pair5_768_896 : BlockTrue pair5 768 896 :=
  block_of_all pair5 768 128 (by decide +kernel)

private theorem pair5_896_1024 : BlockTrue pair5 896 1024 :=
  block_of_all pair5 896 128 (by decide +kernel)

private theorem pair5_1024_1025 : BlockTrue pair5 1024 1025 :=
  block_of_all pair5 1024 1 (by decide +kernel)

theorem pair5_all : BlockTrue pair5 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair5_0_128 pair5_128_256) (join_blocks pair5_256_384 pair5_384_512)) (join_blocks (join_blocks pair5_512_640 pair5_640_768) (join_blocks pair5_768_896 pair5_896_1024))) pair5_1024_1025)

end W96H10FieldFull
