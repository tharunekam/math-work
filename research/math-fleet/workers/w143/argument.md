# A forbidden prime in the 83-divisibility case

The target is the exact H1 proposition in [the parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/178893). The parent was submitted by @lettucrisp. Its lemma `wit` turns a forbidden prime factor of an odd-exponent divisor of `2^a + 1` into a contradiction.

Write `a = v₂(n)`. The hypotheses give `a ≡ 2 (mod 4)`, `3 ∣ a`, and `83 ∣ a`. Thus `498 = 2 · 3 · 83` divides `a`, and `a/498` is odd. Consequently `2^498 + 1 ∣ 2^a + 1`.

The prime `q = 218166829` exceeds the parent reduction's search bound of 50 million. Direct modular exponentiation gives `2^498 mod q = 218166828`, and `q mod 5 = 4`. The hypotheses forbid this prime from dividing `n`. These facts exclude every `n` in this branch and permit the bound `A = 0`.

## Arithmetic cross-check

The factorization of `q − 1` is `2² · 3 · 11 · 83 · 19913`. Taking `g = 7` gives `g^(q−1) mod q = 1`. For the prime divisors `2, 3, 11, 83, 19913`, the corresponding residues `g^((q−1)/p) mod q` are `218166828, 125608712, 202191320, 109258699, 23679881`. Each residue minus one is coprime to `q`. The Lean source checks primality with `norm_num` and divisibility with kernel reduction.

## Files and verification

- Target path on upstream main is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H1.lean`.
- The canonical prerequisite is `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.lean`, Git blob `401b62eb5d3a5b2d5ab206124fc7a901c7762eca`.
- The pinned upstream base is `1c0dc481caf15fcb6713e694ecd98154685bf387`.
- [Official Lean checker run](https://github.com/tharunekam/math-work/actions/runs/47502528981).
