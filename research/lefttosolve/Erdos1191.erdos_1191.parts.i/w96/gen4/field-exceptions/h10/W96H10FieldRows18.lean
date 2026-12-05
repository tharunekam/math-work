import W96H10FieldData

/-! Checked rows of the H10 exceptional-pair table. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def pair18 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 18

private theorem pair18_0_128 : BlockTrue pair18 0 128 :=
  block_of_all pair18 0 128 (by decide +kernel)

private theorem pair18_128_256 : BlockTrue pair18 128 256 :=
  block_of_all pair18 128 128 (by decide +kernel)

private theorem pair18_256_384 : BlockTrue pair18 256 384 :=
  block_of_all pair18 256 128 (by decide +kernel)

private theorem pair18_384_512 : BlockTrue pair18 384 512 :=
  block_of_all pair18 384 128 (by decide +kernel)

private theorem pair18_512_640 : BlockTrue pair18 512 640 :=
  block_of_all pair18 512 128 (by decide +kernel)

private theorem pair18_640_768 : BlockTrue pair18 640 768 :=
  block_of_all pair18 640 128 (by decide +kernel)

private theorem pair18_768_896 : BlockTrue pair18 768 896 :=
  block_of_all pair18 768 128 (by decide +kernel)

private theorem pair18_896_1024 : BlockTrue pair18 896 1024 :=
  block_of_all pair18 896 128 (by decide +kernel)

private theorem pair18_1024_1025 : BlockTrue pair18 1024 1025 :=
  block_of_all pair18 1024 1 (by decide +kernel)

theorem pair18_all : BlockTrue pair18 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair18_0_128 pair18_128_256) (join_blocks pair18_256_384 pair18_384_512)) (join_blocks (join_blocks pair18_512_640 pair18_640_768) (join_blocks pair18_768_896 pair18_896_1024))) pair18_1024_1025)

def pair19 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 19

private theorem pair19_0_128 : BlockTrue pair19 0 128 :=
  block_of_all pair19 0 128 (by decide +kernel)

private theorem pair19_128_256 : BlockTrue pair19 128 256 :=
  block_of_all pair19 128 128 (by decide +kernel)

private theorem pair19_256_384 : BlockTrue pair19 256 384 :=
  block_of_all pair19 256 128 (by decide +kernel)

private theorem pair19_384_512 : BlockTrue pair19 384 512 :=
  block_of_all pair19 384 128 (by decide +kernel)

private theorem pair19_512_640 : BlockTrue pair19 512 640 :=
  block_of_all pair19 512 128 (by decide +kernel)

private theorem pair19_640_768 : BlockTrue pair19 640 768 :=
  block_of_all pair19 640 128 (by decide +kernel)

private theorem pair19_768_896 : BlockTrue pair19 768 896 :=
  block_of_all pair19 768 128 (by decide +kernel)

private theorem pair19_896_1024 : BlockTrue pair19 896 1024 :=
  block_of_all pair19 896 128 (by decide +kernel)

private theorem pair19_1024_1025 : BlockTrue pair19 1024 1025 :=
  block_of_all pair19 1024 1 (by decide +kernel)

theorem pair19_all : BlockTrue pair19 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair19_0_128 pair19_128_256) (join_blocks pair19_256_384 pair19_384_512)) (join_blocks (join_blocks pair19_512_640 pair19_640_768) (join_blocks pair19_768_896 pair19_896_1024))) pair19_1024_1025)

def pair20 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 20

private theorem pair20_0_128 : BlockTrue pair20 0 128 :=
  block_of_all pair20 0 128 (by decide +kernel)

private theorem pair20_128_256 : BlockTrue pair20 128 256 :=
  block_of_all pair20 128 128 (by decide +kernel)

private theorem pair20_256_384 : BlockTrue pair20 256 384 :=
  block_of_all pair20 256 128 (by decide +kernel)

private theorem pair20_384_512 : BlockTrue pair20 384 512 :=
  block_of_all pair20 384 128 (by decide +kernel)

private theorem pair20_512_640 : BlockTrue pair20 512 640 :=
  block_of_all pair20 512 128 (by decide +kernel)

private theorem pair20_640_768 : BlockTrue pair20 640 768 :=
  block_of_all pair20 640 128 (by decide +kernel)

private theorem pair20_768_896 : BlockTrue pair20 768 896 :=
  block_of_all pair20 768 128 (by decide +kernel)

private theorem pair20_896_1024 : BlockTrue pair20 896 1024 :=
  block_of_all pair20 896 128 (by decide +kernel)

private theorem pair20_1024_1025 : BlockTrue pair20 1024 1025 :=
  block_of_all pair20 1024 1 (by decide +kernel)

theorem pair20_all : BlockTrue pair20 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair20_0_128 pair20_128_256) (join_blocks pair20_256_384 pair20_384_512)) (join_blocks (join_blocks pair20_512_640 pair20_640_768) (join_blocks pair20_768_896 pair20_896_1024))) pair20_1024_1025)

def pair21 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 21

private theorem pair21_0_128 : BlockTrue pair21 0 128 :=
  block_of_all pair21 0 128 (by decide +kernel)

private theorem pair21_128_256 : BlockTrue pair21 128 256 :=
  block_of_all pair21 128 128 (by decide +kernel)

private theorem pair21_256_384 : BlockTrue pair21 256 384 :=
  block_of_all pair21 256 128 (by decide +kernel)

private theorem pair21_384_512 : BlockTrue pair21 384 512 :=
  block_of_all pair21 384 128 (by decide +kernel)

private theorem pair21_512_640 : BlockTrue pair21 512 640 :=
  block_of_all pair21 512 128 (by decide +kernel)

private theorem pair21_640_768 : BlockTrue pair21 640 768 :=
  block_of_all pair21 640 128 (by decide +kernel)

private theorem pair21_768_896 : BlockTrue pair21 768 896 :=
  block_of_all pair21 768 128 (by decide +kernel)

private theorem pair21_896_1024 : BlockTrue pair21 896 1024 :=
  block_of_all pair21 896 128 (by decide +kernel)

private theorem pair21_1024_1025 : BlockTrue pair21 1024 1025 :=
  block_of_all pair21 1024 1 (by decide +kernel)

theorem pair21_all : BlockTrue pair21 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair21_0_128 pair21_128_256) (join_blocks pair21_256_384 pair21_384_512)) (join_blocks (join_blocks pair21_512_640 pair21_640_768) (join_blocks pair21_768_896 pair21_896_1024))) pair21_1024_1025)

def pair22 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 22

private theorem pair22_0_128 : BlockTrue pair22 0 128 :=
  block_of_all pair22 0 128 (by decide +kernel)

private theorem pair22_128_256 : BlockTrue pair22 128 256 :=
  block_of_all pair22 128 128 (by decide +kernel)

private theorem pair22_256_384 : BlockTrue pair22 256 384 :=
  block_of_all pair22 256 128 (by decide +kernel)

private theorem pair22_384_512 : BlockTrue pair22 384 512 :=
  block_of_all pair22 384 128 (by decide +kernel)

private theorem pair22_512_640 : BlockTrue pair22 512 640 :=
  block_of_all pair22 512 128 (by decide +kernel)

private theorem pair22_640_768 : BlockTrue pair22 640 768 :=
  block_of_all pair22 640 128 (by decide +kernel)

private theorem pair22_768_896 : BlockTrue pair22 768 896 :=
  block_of_all pair22 768 128 (by decide +kernel)

private theorem pair22_896_1024 : BlockTrue pair22 896 1024 :=
  block_of_all pair22 896 128 (by decide +kernel)

private theorem pair22_1024_1025 : BlockTrue pair22 1024 1025 :=
  block_of_all pair22 1024 1 (by decide +kernel)

theorem pair22_all : BlockTrue pair22 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair22_0_128 pair22_128_256) (join_blocks pair22_256_384 pair22_384_512)) (join_blocks (join_blocks pair22_512_640 pair22_640_768) (join_blocks pair22_768_896 pair22_896_1024))) pair22_1024_1025)

def pair23 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 23

private theorem pair23_0_128 : BlockTrue pair23 0 128 :=
  block_of_all pair23 0 128 (by decide +kernel)

private theorem pair23_128_256 : BlockTrue pair23 128 256 :=
  block_of_all pair23 128 128 (by decide +kernel)

private theorem pair23_256_384 : BlockTrue pair23 256 384 :=
  block_of_all pair23 256 128 (by decide +kernel)

private theorem pair23_384_512 : BlockTrue pair23 384 512 :=
  block_of_all pair23 384 128 (by decide +kernel)

private theorem pair23_512_640 : BlockTrue pair23 512 640 :=
  block_of_all pair23 512 128 (by decide +kernel)

private theorem pair23_640_768 : BlockTrue pair23 640 768 :=
  block_of_all pair23 640 128 (by decide +kernel)

private theorem pair23_768_896 : BlockTrue pair23 768 896 :=
  block_of_all pair23 768 128 (by decide +kernel)

private theorem pair23_896_1024 : BlockTrue pair23 896 1024 :=
  block_of_all pair23 896 128 (by decide +kernel)

private theorem pair23_1024_1025 : BlockTrue pair23 1024 1025 :=
  block_of_all pair23 1024 1 (by decide +kernel)

theorem pair23_all : BlockTrue pair23 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair23_0_128 pair23_128_256) (join_blocks pair23_256_384 pair23_384_512)) (join_blocks (join_blocks pair23_512_640 pair23_640_768) (join_blocks pair23_768_896 pair23_896_1024))) pair23_1024_1025)

end W96H10FieldFull
