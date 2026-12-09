# Every small divisor of the full repeated-41 binary component

Let `u` be the odd half-exponent, and let `N = 4^u + 1`. Under the repeated-41 supplier laws, the original structural hypotheses on the full exponent, and the physical successor law on a support containing all ordinary primes, the positive divisors of `N` through one trillion are exactly **1 and 5**. Every prime divisor other than 5 is ordinary and greater than one trillion. The proof also gives `Nat.Coprime (N/5) ((10^12).factorial)` and the exact identity `Nat.gcd N ((10^12).factorial) = 5`.

These conclusions cover prime factors at composite indices, including the entire half-exponent itself. They require the physical successor law and inclusion of the ordinary support. They impose no upper bound on ordinary primes. The generic theorem uses the explicit divisor gap that every divisor of `u` above 1 is at least 2657. The final theorem obtains this gap from the original scalar assumptions on the full exponent using the established interval result.

## The 317 order certificates

The verified catalogue of session `sess-20261208-2227-4763f2` supplies 305 entries. Checking those entries and the twelve anchors in their original order gives 317 rows, representing 307 distinct values. The same Lean table supplies the prime-index and full-exponent proofs.

| Certificate | Rows | Consequence for the full exponent |
| --- | ---: | --- |
| Odd power of 4 returns to 1 | 246 | A power of 4 cannot equal −1 modulo that row modulus. |
| Small positive power of 16 returns to 1 | 7 | Its nontrivial order would be a divisor of `u` below 2657. |
| Split exponent for 16 | 60 | The first factor is between 2 and 149 and hence coprime to `u`. If the order divided `u`, it would divide the second factor, whose return to 1 is explicitly disproved. |
| Entry 2 | 1 | The binary component is odd. |
| Entry 5 | 2 | The catalogue and the anchor list each contain 5. |
| Exceptional entry 4,434,496,357 | 1 | The order of 16 forces 369,541,363 to divide `u`. The verified supplier collision at 14,781,654,521 excludes it. |

A non-5 prime root consequently lies outside every anchor. The original seed law makes it ordinary. If it were at most one trillion the physical successor law would place it in the checked catalogue, giving the contradiction. Since `u` is odd and indivisible by 5, a calculation modulo 25 proves that 5 divides `N` exactly once. Every prime in the remaining cofactor exceeds the cutoff, which proves the factorial coprimality symbolically. A positive divisor through the cutoff divides the factorial. Coprimality therefore forces it to divide 5.

## The unique index of every prime factor other than 5

For **every odd** `u`, each prime `p ≠ 5` dividing `4^u+1` has a unique odd divisor `d > 1` of `u` such that the multiplicative order of 2 modulo `p` equals `4*d`. For every natural exponent `v`, including zero, `p` divides `4^v+1` exactly when `v` is an odd multiple of `d`. This classification uses no supplier or physical support hypotheses. For example, the order of 2 modulo 61 is 60, giving the composite index 15. Its first three binary roots occur at exponents 15, 45 and 75.

Under the original supplier laws, if `3` does not divide `u`, each **ordinary** prime root greater than 15 is 1 modulo `12*d` for that same unique index. The index can be composite. The full order gives the factor `4*d`, and supplier uniqueness provides the coprime factor 3. The three named results are `Repeated41BinaryPartitionD20.root_iff_odd_multiple`, `order_partition` and `supplier_partition`.

## Verification

The four proof sources are in [the shared lemma directory](../../../../../lemmas). Their compiler and independent kernel receipts accompany this directory. Run `python3 replay.py` to recheck the integer arithmetic of every row, verify the source and output hashes and check every named axiom audit. The [row summary](catalogue-summary.json) records the source hash, certificate categories and multiplicities of the small factors in split rows.

To rebuild, put the verified predecessor objects on `LEAN_PATH`, including the residual modules from [PR #745](https://github.com/tharunekam/math-work/pull/745), the prime-index root witnesses from [PR #749](https://github.com/tharunekam/math-work/pull/749), the original 15 catalogue modules, and the [317-row certificate modules from PR #759](https://github.com/tharunekam/math-work/pull/759), and the [generic prime-index order module from PR #755](https://github.com/tharunekam/math-work/pull/755). In the pinned Mathlib Lake environment run `python3 replay.py --replay MATHLIB OUTPUT`. The program checks the toolchain and Mathlib revisions, recompiles into the empty output directory and runs the stock kernel checker independently on each new object.
