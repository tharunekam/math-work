The affine addition, binary replay and reduction to points over a prime field in ElementaryECReplay.lean are adapted from the following Apache-2.0 components by Kim Morrison, copyright 2026 Lean FRO, LLC.

- https://github.com/leanprover/hex-ecpp/tree/b21d200e360d513ce69ec079db79bac2839fe74b (HexECPP/Affine.lean and HexECPP/Replay.lean)
- https://github.com/leanprover/hex-ecpp-theory/tree/fabefbf0d215b624bdadb954badd72808424c689 (HexECPPTheory/Reduction.lean and the initial scalar-replay soundness part of HexECPPTheory/Soundness.lean)

This research adaptation uses pinned Mathlib's binary size, a new elementary criterion using the bound of 2p+1 over the residue field, and a dedicated chain generator. The two original deposits declare Lean 4.35.0-rc3. This adaptation targets stock Lean 4.33.1. The original license accompanies the source.
