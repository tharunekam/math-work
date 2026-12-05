# All upper periods 101 through 200 fail the registered A087597 witness test

No nonconstant upper block of any width from 101 through 200, at any high prefix or lower block, can satisfy the registered H2 certificate. Repetition preserves the two normalized endpoint fractions, so these widths are also excluded as shortest upper periods inside longer blocks. Together with the earlier proof for widths 1 through 100, a hypothetical H2 witness must have primitive upper width at least **201**. This bounds one construction for A087597. The infinitude question remains open.

The verifier checked **14,672** input-residue and square-class combinations. No nonconstant input produced a compatible cyclic difference output. The largest square-root denominator permitted by the factorizations was 111, at width 111. These counts include constant words and the two endpoint conventions.

## The finite enumeration

For width `w`, write `Q=10ʷ−1` and let `v` be the largest integer with `v²|Q`. The two endpoint equations force the fractional parts of the input and its cyclic difference to be rational squares in the same scale `c∈{2,5}`, up to integers. In each reduced fraction the denominator is a square dividing `Q`. Thus, with `M=v²`, every candidate is represented by an input numerator `r≡ca² (mod M)`, `0≤r≤M`. The endpoint `r=M` accounts for the alternative all-nines representation.

The upper block is then exactly `B=rQ/M`, padded to `w` digits. Compute its `w` cyclic adjacent differences, including the seam, and call their value `E`. A necessary condition is that `ME/Q` is an integer whose residue modulo `M` has the same form `cb²`. The verifier enumerates all such input residues for each of the two scales. The separate constant-block descent excludes the constant case. [Endpoint derivation and periods 1–100](https://github.com/tharunekam/math-work/tree/50d14f9f5a54ab7f22671e5e81901386a48f21f1/research/math-fleet/workers/w125/h2-screen)

## Independent arithmetic verification

Run `python3 -I replay.py` from this directory or supply its path. The replay uses the Python standard library and the attached `certificates.json`. Its complete per-width output is in `receipt.json`.

1. It verifies 1,679 primes with recursive Lucas certificates, including the base prime two. Every factorization of `p−1` is checked, and each modular witness is recomputed.
2. It verifies 198 further primes using elliptic curve primality certificates. PARI/GP 2.17.2 generated the certificates and checked them during generation. The independent Python replay reconstructs each curve, checks that its discriminant is a unit modulo the candidate, and performs scalar multiplication with an explicit modular inversion at every affine addition. At each step it verifies a nonzero point of prime order `q>(N^(1/4)+1)²`. If `N` were composite, reduction modulo its smallest prime divisor would contradict Hasse's bound. Every terminal prime has a Lucas certificate in the same file. [PARI/GP documentation, section 3.8.77](https://pari.math.u-bordeaux.fr/pub/pari/manuals/2.17.1/users.pdf)
3. It verifies that every supplied prime factorization multiplies to precisely `10ʷ−1`, computes the maximal square divisor, and performs the endpoint test above. An independent little-endian integer enumeration returned the same 14,672 checks and zero nonconstant survivors.

Public repunit tables supplied candidate factors. Their primality annotations are outside the proof. The archived arithmetic certificates establish the primality and product identities independently. [Repunit factor candidates for 101–200](https://stdkmd.net/nrr/repunit/tm.cgi?p=2&t=1)
