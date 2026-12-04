# Packing a search cutoff by its child count

**Scope.** This is a certificate-encoding experiment for the already frozen High search prefix. Its rows are closed subtrees; the High root remains open. The Python result is not a Lean proof. The search framework ultimately derives from @nocluetoday's PR 52334, at head `437342f54bc5f1b4e2771b7175215298c7bbe742`. The new rank encoder, tests, and layout are in `generator/rank_cutoff_experiment.py`.

## Why a cutoff can often be omitted

At a saved state `X,N`, let `U` be the frozen accepted cutoff. The old node consists of a positive Boolean guard at `(U,16U)` and its ordered surviving child primes from the half-open interval `[N,U)`. Many integer cutoffs have the same list of children.

Recompute the existing rough ceiling: start `h=max(5,N)`, double `h` until the original rough test holds, then round its displacement `h-N` upward on the original eight-significant-bit grid. Call the result `H`. The frozen bisection selected its unrounded endpoint in `[max(5,N),h]`, and the rounding map is monotone, so `H≥ U`.

Enumerate the usual sorted, duplicate-free, non-skipped candidate list in `[N,H)`. Let `k` be the old child count. The first `k` candidates are precisely the old child list. Set `U'` to the next candidate if one exists, and to `H` otherwise. This introduces no additional child: the candidate at `U'` is outside `[N,U')`. The decoder always checks the original sharp guard at `U',16U'`. If the guard fails, the encoder records an explicit old cutoff instead. In particular, the argument does not assume the implemented sharp predicate is monotone. For `k=0` and `N≥5`, first try the existing terminal shortcut `U'=N`, with its sharp guard. This avoids constructing `H` for many leaves.

The finite-set argument about the lists is explanatory. A sound implementation can use the existing Lean checker directly at every decoded `U'`, so an error in Python, the rounding proof, or the decoder cannot establish a false theorem. The decoder must reconstruct *exactly* the original candidate predicate, sorted unique ordering, parameters, and final guard, and must retain explicit fallback.

## Concrete bit code

Bits are appended in order into a byte stream, least significant bit first in each byte. The threshold `T=5` is fixed, not fitted separately to branches.

| Record | Bits |
| --- | --- |
| Rank `k<5` | `k` zero bits, then one |
| Rank `k≥5` | Five zero bits, then one, then an Elias-gamma length code for `k-4`; its low-order payload bits are in low-to-high order |
| Explicit cutoff | Five zero bits, then zero, then the original zero/nonzero tag and, for nonzero displacement, the eight-bit mantissa and six-bit exponent |

The encoder also implements the inverse prefix-code reader and checks every decoded record. A tree with an ordinary unary encoding of every arity would use `2n-1` bits, because its arities sum to `n-1`. The large-rank escape and explicit cutoffs change that exact identity but preserve its practical implication here: a low-arity tree admits roughly two bits per node. This is an achieved bit count only for the measured data, not a bound on all search trees.

## Implementation tradeoff

The rank encoding reconstructs a rough ceiling and enumerates a potentially larger interval than explicit-cutoff packing. The receipts count these extra guard/candidate operations and report ordinary Python timings. CPU time or memory for kernel replay is **not measured** by these tests: the future Lean decoder needs its own small representative pilot, especially for computing the rough ceiling, enumerating survivors up to `H`, sorting and deduplicating them, and selecting the `k`-th one. Byte-stream files for the entire frozen prefix concatenate closed nodes in preorder while skipping open frames; each listed disjoint complete subtree has an exact independently usable bit offset and length. A prefix with holes must never be passed off as a complete root certificate.

The baseline in these receipts is the previously proposed one-bit zero displacement, otherwise one tag plus eight mantissa and six exponent bits. Neither that baseline nor the rank proposal includes Lean source, chunk interfaces, integer literals, or certificate decoder overhead. Any decimal digit counts are only upper bounds for the packed payload, **not** estimates of final verified source size.

## Results on the frozen 100,000-node prefix

Of 100,000 entered nodes, 99,977 have completed subtrees. On exactly those 99,977 rows, five needed explicit cutoffs and 99,972 used their rank. All recoded sharp guards passed, all independently recomputed child lists exactly matched the original stored lists, and the encoder's 202,673-bit stream decoded to the same 99,977 records. The binary file occupies 25,335 bytes including final-byte padding. The one/fifteen-bit fixed-field baseline would use 1,096,049 bits. The rank result saves 81.51% of those payload bits.

The rank encoder made 116,647 sharp tests, including the extra terminal and fallback tests. It used the rough ceiling 71,146 times: 421,079 rough-test calls, 3,915,996 broad interval candidates before the skip filter and 278,087 survivors. The remaining 28,831 rows used the immediate terminal shortcut. The total Python verification and encoding loop took 45.49 seconds. The five explicit failures are genuine evidence that enlarging the cutoff cannot be assumed to preserve the implemented guard.

For source cost, `rank_literal_costs.py` actually renders decimal digits, one sentinel bit per block, and complete ASCII `private def rankBlockNNNNN : Nat := <digits>` declaration lines with newlines. This measures the stated presentation, without relying on a bit-to-decimal approximation:

| Records per block | Blocks | Decimal digits including sentinels | Bytes of declaration lines |
| ---: | ---: | ---: | ---: |
| 99,977 | 1 | 61,011 | 61,048 |
| 4,096 | 25 | 61,028 | 61,953 |
| 1,024 | 98 | 61,080 | 64,706 |
| 256 | 391 | 61,293 | 75,760 |
| 64 | 1,563 | 62,181 | 120,012 |

These are **data-declaration bytes only**. The decoder, mathematical lemmas, hole interfaces and applications are excluded. The declarations encode this incomplete prefix; the total size of a complete proof cannot be determined from this measurement. The receipt hashes every exact rendered declaration sequence. It does not suggest that the single 61,011-digit literal is a practical chunk for Lean.

The largest completed subtree, rooted at the choice 17 after 5, 7, 11, 13, has 38,386 nodes; its separate rank payload is 77,961 bits and 9,746 bytes including padding. A separate eight-node real v9 subtree (id 9085) gives a small transparent replay pilot for the existing Strong checker. All its old cutoffs and recoded cutoffs also passed the *weaker*, already-proved Strong formula in Python, independently of v9's global residue and finite-window refinements. Its 15 payload bits, with one high sentinel bit, give Nat 61092. The eight-node check remains a pilot until the Lean kernel accepts the new decoder and application.
