# Exact dyadic decoding for adjacent factorial moments

Let W_b(P) denote the weighted sum in the canonical A359795 reductions. Adjoining a previously unused index j gives

$$
W_b(P\cup\{j\})=W_b(P)+b\,2^{j+1}W_{b+1}(P).
$$

This is the powerset insertion identity; a canonical proof appears in the earlier reduction by jknollm. Every W_b(P) is odd, since the empty-subset term is 1 and every other term has an even weight.

For a fixed exceptional support T, start with Y=W_3(T), the empty ordinary prefix P, and R=Y−1. If R>0 and an ordinary completion exists, its least remaining weight is exactly 2^k where k=v₂(R). Adding an index h with exponent at least k+1 changes the total by a multiple of 2^(k+1). Adding the one smallest index with exponent k changes it by precisely 2^k times the odd W_2(P). Higher indices cannot change the resulting low digit. Consequently the next index is forced, and after adding it the new residual has strictly higher valuation or is zero. A negative residual proves that no finite ordinary support can realize Y. A zero residual recovers a complete and unique support. When the residual is positive its value decreases at every insertion, so the decoder terminates without an a priori bound on ordinary indices or cardinality.

The C++ implementation uses GMP arbitrary-precision integers throughout. It maintains the elementary symmetric functions of the current weights and recomputes W_2(P) exactly as needed. It round-trips every ordinary subset of the first nine indices before scanning. With T contained in the first 19 indices there are 256,671 odd, adjacent supports, and none has a finite ordinary counterpart of either parity.

The independent core Lean file proves soundness of a conservative binary-prefix rejection for every finite ascending support. Each bit either inserts a new weight or skips that exponent. A kernel evaluation rejects the exact exceptional support {0,1,2}, whose value is 4555, against ordinary supports of arbitrary size. The formalization represents moments by their insertion recurrence. It has been checked locally with Lean 4.33.1; its printed axiom dependencies are in decoder-lean.log. The full target, which quantifies over all adjacent exceptional supports, remains open.

The all-translates mode uses the independent leading-factor comparison to check each fixed exceptional offset shape over its entire possible range of common translates. Its bounds and numerical outputs are tracked separately from the unrestricted-support prefix proof.
