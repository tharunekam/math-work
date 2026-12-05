import W96H10FieldData

/-! Checked rows of the H10 exceptional-pair table. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def pair24 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 24

private theorem pair24_0_128 : BlockTrue pair24 0 128 :=
  block_of_all pair24 0 128 (by decide +kernel)

private theorem pair24_128_256 : BlockTrue pair24 128 256 :=
  block_of_all pair24 128 128 (by decide +kernel)

private theorem pair24_256_384 : BlockTrue pair24 256 384 :=
  block_of_all pair24 256 128 (by decide +kernel)

private theorem pair24_384_512 : BlockTrue pair24 384 512 :=
  block_of_all pair24 384 128 (by decide +kernel)

private theorem pair24_512_640 : BlockTrue pair24 512 640 :=
  block_of_all pair24 512 128 (by decide +kernel)

private theorem pair24_640_768 : BlockTrue pair24 640 768 :=
  block_of_all pair24 640 128 (by decide +kernel)

private theorem pair24_768_896 : BlockTrue pair24 768 896 :=
  block_of_all pair24 768 128 (by decide +kernel)

private theorem pair24_896_1024 : BlockTrue pair24 896 1024 :=
  block_of_all pair24 896 128 (by decide +kernel)

private theorem pair24_1024_1025 : BlockTrue pair24 1024 1025 :=
  block_of_all pair24 1024 1 (by decide +kernel)

theorem pair24_all : BlockTrue pair24 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair24_0_128 pair24_128_256) (join_blocks pair24_256_384 pair24_384_512)) (join_blocks (join_blocks pair24_512_640 pair24_640_768) (join_blocks pair24_768_896 pair24_896_1024))) pair24_1024_1025)

def pair25 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 25

private theorem pair25_0_128 : BlockTrue pair25 0 128 :=
  block_of_all pair25 0 128 (by decide +kernel)

private theorem pair25_128_256 : BlockTrue pair25 128 256 :=
  block_of_all pair25 128 128 (by decide +kernel)

private theorem pair25_256_384 : BlockTrue pair25 256 384 :=
  block_of_all pair25 256 128 (by decide +kernel)

private theorem pair25_384_512 : BlockTrue pair25 384 512 :=
  block_of_all pair25 384 128 (by decide +kernel)

private theorem pair25_512_640 : BlockTrue pair25 512 640 :=
  block_of_all pair25 512 128 (by decide +kernel)

private theorem pair25_640_768 : BlockTrue pair25 640 768 :=
  block_of_all pair25 640 128 (by decide +kernel)

private theorem pair25_768_896 : BlockTrue pair25 768 896 :=
  block_of_all pair25 768 128 (by decide +kernel)

private theorem pair25_896_1024 : BlockTrue pair25 896 1024 :=
  block_of_all pair25 896 128 (by decide +kernel)

private theorem pair25_1024_1025 : BlockTrue pair25 1024 1025 :=
  block_of_all pair25 1024 1 (by decide +kernel)

theorem pair25_all : BlockTrue pair25 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair25_0_128 pair25_128_256) (join_blocks pair25_256_384 pair25_384_512)) (join_blocks (join_blocks pair25_512_640 pair25_640_768) (join_blocks pair25_768_896 pair25_896_1024))) pair25_1024_1025)

def pair26 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 26

private theorem pair26_0_128 : BlockTrue pair26 0 128 :=
  block_of_all pair26 0 128 (by decide +kernel)

private theorem pair26_128_256 : BlockTrue pair26 128 256 :=
  block_of_all pair26 128 128 (by decide +kernel)

private theorem pair26_256_384 : BlockTrue pair26 256 384 :=
  block_of_all pair26 256 128 (by decide +kernel)

private theorem pair26_384_512 : BlockTrue pair26 384 512 :=
  block_of_all pair26 384 128 (by decide +kernel)

private theorem pair26_512_640 : BlockTrue pair26 512 640 :=
  block_of_all pair26 512 128 (by decide +kernel)

private theorem pair26_640_768 : BlockTrue pair26 640 768 :=
  block_of_all pair26 640 128 (by decide +kernel)

private theorem pair26_768_896 : BlockTrue pair26 768 896 :=
  block_of_all pair26 768 128 (by decide +kernel)

private theorem pair26_896_1024 : BlockTrue pair26 896 1024 :=
  block_of_all pair26 896 128 (by decide +kernel)

private theorem pair26_1024_1025 : BlockTrue pair26 1024 1025 :=
  block_of_all pair26 1024 1 (by decide +kernel)

theorem pair26_all : BlockTrue pair26 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair26_0_128 pair26_128_256) (join_blocks pair26_256_384 pair26_384_512)) (join_blocks (join_blocks pair26_512_640 pair26_640_768) (join_blocks pair26_768_896 pair26_896_1024))) pair26_1024_1025)

def pair27 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 27

private theorem pair27_0_128 : BlockTrue pair27 0 128 :=
  block_of_all pair27 0 128 (by decide +kernel)

private theorem pair27_128_256 : BlockTrue pair27 128 256 :=
  block_of_all pair27 128 128 (by decide +kernel)

private theorem pair27_256_384 : BlockTrue pair27 256 384 :=
  block_of_all pair27 256 128 (by decide +kernel)

private theorem pair27_384_512 : BlockTrue pair27 384 512 :=
  block_of_all pair27 384 128 (by decide +kernel)

private theorem pair27_512_640 : BlockTrue pair27 512 640 :=
  block_of_all pair27 512 128 (by decide +kernel)

private theorem pair27_640_768 : BlockTrue pair27 640 768 :=
  block_of_all pair27 640 128 (by decide +kernel)

private theorem pair27_768_896 : BlockTrue pair27 768 896 :=
  block_of_all pair27 768 128 (by decide +kernel)

private theorem pair27_896_1024 : BlockTrue pair27 896 1024 :=
  block_of_all pair27 896 128 (by decide +kernel)

private theorem pair27_1024_1025 : BlockTrue pair27 1024 1025 :=
  block_of_all pair27 1024 1 (by decide +kernel)

theorem pair27_all : BlockTrue pair27 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair27_0_128 pair27_128_256) (join_blocks pair27_256_384 pair27_384_512)) (join_blocks (join_blocks pair27_512_640 pair27_640_768) (join_blocks pair27_768_896 pair27_896_1024))) pair27_1024_1025)

def pair28 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 28

private theorem pair28_0_128 : BlockTrue pair28 0 128 :=
  block_of_all pair28 0 128 (by decide +kernel)

private theorem pair28_128_256 : BlockTrue pair28 128 256 :=
  block_of_all pair28 128 128 (by decide +kernel)

private theorem pair28_256_384 : BlockTrue pair28 256 384 :=
  block_of_all pair28 256 128 (by decide +kernel)

private theorem pair28_384_512 : BlockTrue pair28 384 512 :=
  block_of_all pair28 384 128 (by decide +kernel)

private theorem pair28_512_640 : BlockTrue pair28 512 640 :=
  block_of_all pair28 512 128 (by decide +kernel)

private theorem pair28_640_768 : BlockTrue pair28 640 768 :=
  block_of_all pair28 640 128 (by decide +kernel)

private theorem pair28_768_896 : BlockTrue pair28 768 896 :=
  block_of_all pair28 768 128 (by decide +kernel)

private theorem pair28_896_1024 : BlockTrue pair28 896 1024 :=
  block_of_all pair28 896 128 (by decide +kernel)

private theorem pair28_1024_1025 : BlockTrue pair28 1024 1025 :=
  block_of_all pair28 1024 1 (by decide +kernel)

theorem pair28_all : BlockTrue pair28 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair28_0_128 pair28_128_256) (join_blocks pair28_256_384 pair28_384_512)) (join_blocks (join_blocks pair28_512_640 pair28_640_768) (join_blocks pair28_768_896 pair28_896_1024))) pair28_1024_1025)

def pair29 : ℕ → Bool := pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects 29

private theorem pair29_0_128 : BlockTrue pair29 0 128 :=
  block_of_all pair29 0 128 (by decide +kernel)

private theorem pair29_128_256 : BlockTrue pair29 128 256 :=
  block_of_all pair29 128 128 (by decide +kernel)

private theorem pair29_256_384 : BlockTrue pair29 256 384 :=
  block_of_all pair29 256 128 (by decide +kernel)

private theorem pair29_384_512 : BlockTrue pair29 384 512 :=
  block_of_all pair29 384 128 (by decide +kernel)

private theorem pair29_512_640 : BlockTrue pair29 512 640 :=
  block_of_all pair29 512 128 (by decide +kernel)

private theorem pair29_640_768 : BlockTrue pair29 640 768 :=
  block_of_all pair29 640 128 (by decide +kernel)

private theorem pair29_768_896 : BlockTrue pair29 768 896 :=
  block_of_all pair29 768 128 (by decide +kernel)

private theorem pair29_896_1024 : BlockTrue pair29 896 1024 :=
  block_of_all pair29 896 128 (by decide +kernel)

private theorem pair29_1024_1025 : BlockTrue pair29 1024 1025 :=
  block_of_all pair29 1024 1 (by decide +kernel)

theorem pair29_all : BlockTrue pair29 0 1025 :=
  (join_blocks (join_blocks (join_blocks (join_blocks pair29_0_128 pair29_128_256) (join_blocks pair29_256_384 pair29_384_512)) (join_blocks (join_blocks pair29_512_640 pair29_640_768) (join_blocks pair29_768_896 pair29_896_1024))) pair29_1024_1025)

end W96H10FieldFull
