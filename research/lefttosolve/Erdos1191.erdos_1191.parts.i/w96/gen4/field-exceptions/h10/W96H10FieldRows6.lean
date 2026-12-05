import W96H10FieldData

/-! Checked rows of the H10 exceptional-pair table. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def pair6 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 6

private theorem pair6_0_128 : BlockTrue pair6 0 128 :=
  block_of_all pair6 0 128 (by decide +kernel)

private theorem pair6_128_256 : BlockTrue pair6 128 256 :=
  block_of_all pair6 128 128 (by decide +kernel)

private theorem pair6_256_384 : BlockTrue pair6 256 384 :=
  block_of_all pair6 256 128 (by decide +kernel)

private theorem pair6_384_512 : BlockTrue pair6 384 512 :=
  block_of_all pair6 384 128 (by decide +kernel)

private theorem pair6_512_640 : BlockTrue pair6 512 640 :=
  block_of_all pair6 512 128 (by decide +kernel)

private theorem pair6_640_768 : BlockTrue pair6 640 768 :=
  block_of_all pair6 640 128 (by decide +kernel)

private theorem pair6_768_896 : BlockTrue pair6 768 896 :=
  block_of_all pair6 768 128 (by decide +kernel)

private theorem pair6_896_1024 : BlockTrue pair6 896 1024 :=
  block_of_all pair6 896 128 (by decide +kernel)

private theorem pair6_1024_1025 : BlockTrue pair6 1024 1025 :=
  block_of_all pair6 1024 1 (by decide +kernel)

theorem pair6_all : BlockTrue pair6 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair6_0_128 pair6_128_256) (join_blocks pair6_256_384 pair6_384_512)) (join_blocks (join_blocks pair6_512_640 pair6_640_768) (join_blocks pair6_768_896 pair6_896_1024))) pair6_1024_1025)

def pair7 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 7

private theorem pair7_0_128 : BlockTrue pair7 0 128 :=
  block_of_all pair7 0 128 (by decide +kernel)

private theorem pair7_128_256 : BlockTrue pair7 128 256 :=
  block_of_all pair7 128 128 (by decide +kernel)

private theorem pair7_256_384 : BlockTrue pair7 256 384 :=
  block_of_all pair7 256 128 (by decide +kernel)

private theorem pair7_384_512 : BlockTrue pair7 384 512 :=
  block_of_all pair7 384 128 (by decide +kernel)

private theorem pair7_512_640 : BlockTrue pair7 512 640 :=
  block_of_all pair7 512 128 (by decide +kernel)

private theorem pair7_640_768 : BlockTrue pair7 640 768 :=
  block_of_all pair7 640 128 (by decide +kernel)

private theorem pair7_768_896 : BlockTrue pair7 768 896 :=
  block_of_all pair7 768 128 (by decide +kernel)

private theorem pair7_896_1024 : BlockTrue pair7 896 1024 :=
  block_of_all pair7 896 128 (by decide +kernel)

private theorem pair7_1024_1025 : BlockTrue pair7 1024 1025 :=
  block_of_all pair7 1024 1 (by decide +kernel)

theorem pair7_all : BlockTrue pair7 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair7_0_128 pair7_128_256) (join_blocks pair7_256_384 pair7_384_512)) (join_blocks (join_blocks pair7_512_640 pair7_640_768) (join_blocks pair7_768_896 pair7_896_1024))) pair7_1024_1025)

def pair8 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 8

private theorem pair8_0_128 : BlockTrue pair8 0 128 :=
  block_of_all pair8 0 128 (by decide +kernel)

private theorem pair8_128_256 : BlockTrue pair8 128 256 :=
  block_of_all pair8 128 128 (by decide +kernel)

private theorem pair8_256_384 : BlockTrue pair8 256 384 :=
  block_of_all pair8 256 128 (by decide +kernel)

private theorem pair8_384_512 : BlockTrue pair8 384 512 :=
  block_of_all pair8 384 128 (by decide +kernel)

private theorem pair8_512_640 : BlockTrue pair8 512 640 :=
  block_of_all pair8 512 128 (by decide +kernel)

private theorem pair8_640_768 : BlockTrue pair8 640 768 :=
  block_of_all pair8 640 128 (by decide +kernel)

private theorem pair8_768_896 : BlockTrue pair8 768 896 :=
  block_of_all pair8 768 128 (by decide +kernel)

private theorem pair8_896_1024 : BlockTrue pair8 896 1024 :=
  block_of_all pair8 896 128 (by decide +kernel)

private theorem pair8_1024_1025 : BlockTrue pair8 1024 1025 :=
  block_of_all pair8 1024 1 (by decide +kernel)

theorem pair8_all : BlockTrue pair8 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair8_0_128 pair8_128_256) (join_blocks pair8_256_384 pair8_384_512)) (join_blocks (join_blocks pair8_512_640 pair8_640_768) (join_blocks pair8_768_896 pair8_896_1024))) pair8_1024_1025)

def pair9 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 9

private theorem pair9_0_128 : BlockTrue pair9 0 128 :=
  block_of_all pair9 0 128 (by decide +kernel)

private theorem pair9_128_256 : BlockTrue pair9 128 256 :=
  block_of_all pair9 128 128 (by decide +kernel)

private theorem pair9_256_384 : BlockTrue pair9 256 384 :=
  block_of_all pair9 256 128 (by decide +kernel)

private theorem pair9_384_512 : BlockTrue pair9 384 512 :=
  block_of_all pair9 384 128 (by decide +kernel)

private theorem pair9_512_640 : BlockTrue pair9 512 640 :=
  block_of_all pair9 512 128 (by decide +kernel)

private theorem pair9_640_768 : BlockTrue pair9 640 768 :=
  block_of_all pair9 640 128 (by decide +kernel)

private theorem pair9_768_896 : BlockTrue pair9 768 896 :=
  block_of_all pair9 768 128 (by decide +kernel)

private theorem pair9_896_1024 : BlockTrue pair9 896 1024 :=
  block_of_all pair9 896 128 (by decide +kernel)

private theorem pair9_1024_1025 : BlockTrue pair9 1024 1025 :=
  block_of_all pair9 1024 1 (by decide +kernel)

theorem pair9_all : BlockTrue pair9 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair9_0_128 pair9_128_256) (join_blocks pair9_256_384 pair9_384_512)) (join_blocks (join_blocks pair9_512_640 pair9_640_768) (join_blocks pair9_768_896 pair9_896_1024))) pair9_1024_1025)

def pair10 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 10

private theorem pair10_0_128 : BlockTrue pair10 0 128 :=
  block_of_all pair10 0 128 (by decide +kernel)

private theorem pair10_128_256 : BlockTrue pair10 128 256 :=
  block_of_all pair10 128 128 (by decide +kernel)

private theorem pair10_256_384 : BlockTrue pair10 256 384 :=
  block_of_all pair10 256 128 (by decide +kernel)

private theorem pair10_384_512 : BlockTrue pair10 384 512 :=
  block_of_all pair10 384 128 (by decide +kernel)

private theorem pair10_512_640 : BlockTrue pair10 512 640 :=
  block_of_all pair10 512 128 (by decide +kernel)

private theorem pair10_640_768 : BlockTrue pair10 640 768 :=
  block_of_all pair10 640 128 (by decide +kernel)

private theorem pair10_768_896 : BlockTrue pair10 768 896 :=
  block_of_all pair10 768 128 (by decide +kernel)

private theorem pair10_896_1024 : BlockTrue pair10 896 1024 :=
  block_of_all pair10 896 128 (by decide +kernel)

private theorem pair10_1024_1025 : BlockTrue pair10 1024 1025 :=
  block_of_all pair10 1024 1 (by decide +kernel)

theorem pair10_all : BlockTrue pair10 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair10_0_128 pair10_128_256) (join_blocks pair10_256_384 pair10_384_512)) (join_blocks (join_blocks pair10_512_640 pair10_640_768) (join_blocks pair10_768_896 pair10_896_1024))) pair10_1024_1025)

def pair11 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 11

private theorem pair11_0_128 : BlockTrue pair11 0 128 :=
  block_of_all pair11 0 128 (by decide +kernel)

private theorem pair11_128_256 : BlockTrue pair11 128 256 :=
  block_of_all pair11 128 128 (by decide +kernel)

private theorem pair11_256_384 : BlockTrue pair11 256 384 :=
  block_of_all pair11 256 128 (by decide +kernel)

private theorem pair11_384_512 : BlockTrue pair11 384 512 :=
  block_of_all pair11 384 128 (by decide +kernel)

private theorem pair11_512_640 : BlockTrue pair11 512 640 :=
  block_of_all pair11 512 128 (by decide +kernel)

private theorem pair11_640_768 : BlockTrue pair11 640 768 :=
  block_of_all pair11 640 128 (by decide +kernel)

private theorem pair11_768_896 : BlockTrue pair11 768 896 :=
  block_of_all pair11 768 128 (by decide +kernel)

private theorem pair11_896_1024 : BlockTrue pair11 896 1024 :=
  block_of_all pair11 896 128 (by decide +kernel)

private theorem pair11_1024_1025 : BlockTrue pair11 1024 1025 :=
  block_of_all pair11 1024 1 (by decide +kernel)

theorem pair11_all : BlockTrue pair11 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair11_0_128 pair11_128_256) (join_blocks pair11_256_384 pair11_384_512)) (join_blocks (join_blocks pair11_512_640 pair11_640_768) (join_blocks pair11_768_896 pair11_896_1024))) pair11_1024_1025)

end W96H10FieldFull
