# Exact search and proof checkpoint

## All multiplicities at fixed largest primes

The full q=43 calculation now excludes all 14 terminal-exponent cases remaining after the forced support bounds. Its 4,832 full-width residue matches fail the complete product-code equality. A list-based join and a separate streaming join give identical counts for every case.

The streaming calculation also completes q=47. It visits1,361,870 left configurations and2,394,416 right configurations over the complete terminal cases. All 7,182 full-width residue matches fail the complete equality. Exponent 15 is excluded separately by the forced-support exponent bound 14. Combined with the previous complete 37- and 41-prime searches, every fixed point must have largest prime at least 53.

The tighter pruning uses the actual leading prefix plus one. For the suffix traversal it uses the maximum exact prefix gain over all retained left configurations. The streaming implementation retains one prefix residue table and evaluates every full-width congruence and final integer equality. Source hashes and completion markers are stored in the output. Each terminal case is checkpointed separately.

The independent small tests still cover 2,818,011 full Cartesian-product comparisons for largest primes 7, 11 and 13. The original all-at-once 43-prime attempt exhausted memory. Its replacement completed with streamed right configurations. An initial unpublished tightening attempt reused the decimal-width variable for its bound, was interrupted and corrected before any completed result was accepted. All reported tightened results were generated after the correction and replayed with the exact small cases. A brief full-disk condition interrupted the first 47-prime run. Its complete replacement has an explicit final completion marker.

## Powerful numbers with a terminal square

The independent integer-only pass for 100,000 ≤ q ≤ 999,999 completed 1,958 prefix configurations, 963 eligible larger primes, 7,073,916 suffix configurations and 35,636,702 discriminants. Every discriminant is nonsquare. Together with the previously cross-checked q ≥ 1,000,000 range, this lowers the remaining powerful terminal-square range to q < 100,000. The separate Fraction-based traversal of this new interval is still running.

## Terminal singleton periods

The complete integral-progressions search now excludes every exact multiplicative period 69 through 83. It examines 535,998 exact denominator divisors and 1,827,380 possible leading-code widths, with no valid prefix encoding. These extend the previously completed periods 1 through 68. All prime factors used by the new rows were replayed through complete Lucas certificates, with 363 required primes verified from a 641-entry certificate pool. Each full factorization is multiplied back to 10^k−1.

The repunit table supplied factorization candidates. The archived exact factorization data, extraction code, complete primality certificates and integer products supply the verification. The ongoing search above 83 is outside this completed checkpoint. [Repunit factorization table](https://stdkmd.net/nrr/repunit/)

## Lean verification

The expanded `ConcatenationBound` module contains five kernel-checked declarations, including exponent replacement with both surrounding blocks. `SquareWidthObstruction` contains four additional kernel-checked declarations. All nine have clean stdout and only `propext` and `Quot.sound` in their axiom closures. Exact commands, Lean commit, source Git hashes and object SHA256 digests are stored in the receipts. The existing pinned hosted workflow now includes both modules.

The exact registered root has an active lead seat. Its positive-controlled signed and pending checks at 03:30 UTC returned no direct root or missing R1.H1/R2.H1 filing. The pending watermark was 03:16:53 UTC. The original existence theorem remains open.
