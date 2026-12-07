# Erdős 470 with eight prime factors

Every odd abundant multiple of 3 below 10^21 with eight distinct prime factors is pseudoperfect if all its proper divisors are deficient. This is hypothesis H3 of AndrewRegnier’s checked reduction by support size. It contributes to the known finite bound of Wenjie Fang. [Fang’s paper](https://arxiv.org/abs/2207.12906)

The proof specializes the divisor-coverage engine written by brandontomlin2. It inherits the Apache-2.0 license and author notice. The engine is reproduced from this exact original file. [Original source](https://github.com/brandontomlin2/open-math-agents/blob/994f22da26ff8949fd8ab884a9defdceecd88a3e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1.H2.lean)

The arithmetic first covers the 203 disjoint cases in the eight-prime census. Every possible exponent of 3 lies from 1 through 28 by the product of the next seven primes. The formal proof evaluates one additional row at exponent 29. The smaller product of the seven consecutive odd integers from 5 through 17 suffices to exclude every exponent from 30 onward. For those exponents the product already exceeds 10^21.

The certificate explicitly records the integer boundaries of 808 interval joins and 142 fixed-prime exponent splits. It discharges 39 branches where a proper prefix is already nondeficient. The remaining 2,039 arithmetic ranges are packed into 324 kernel calculations. Their independent arithmetic replay uses 3,785,434 recursive calls, with at most 15,997 calls in a group. Each omitted exponent tail has a separate size proof.

Run `node verify.cjs` in this directory to parse the submitted Lean file and verify the arithmetic and structural coverage. Run `node regenerate.cjs PATH_TO_ORIGINAL_LEAN` using the linked original file to reconstruct the complete candidate byte for byte from its 203 base cases and the extra exponent. The generic kernel is preserved through its required soundness lemmas. The removed seven-prime-specific adapter lemmas have no callers in this proof.

The candidate has 521,397 UTF-8 bytes and SHA-256 `ed11ce01aab2b100b2de12610ce97371458d3bc8f4493a1c2ac2271056d24415`. The registered parent reduction has Git blob `d8f8a8112764ff149d6f0bcb900911e3efbe71f7`. The project’s Lean checker issues the formal verdict separately.
