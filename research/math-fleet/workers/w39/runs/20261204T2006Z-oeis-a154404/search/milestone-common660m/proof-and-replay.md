# Exhaustive finite Hou–Zeng search in the shared residue class

Every integer `n ≡ 577507 (mod 1742262)` with `50,000,000,000,001 ≤ n ≤ 1,200,000,000,000,000` has at least three distinct odd prime residuals `n − F_s − C_t ≥ 3` with `s ≥ 2` and `t ≥ 1`. All 660,061,460 members of this progression were checked in four consecutive segments. The segment and chunk receipts are in `common-final-audit.json`. The original universal problem remains open.

The modulus is the product of 2, 3, 17, 19, 29 and 31. The two separately certified exact-three examples, 166783506456973 and 923076444540835, both lie in this class. The remaining search cells outside the stated class and interval are outside this finite computation.

## How the finite check works

A segment first chooses eligible distinct shifts `x` for which `gcd(n₀ − x, M) = 1`, where `n₀` is its first progression member and `M` is the step. For each such shift the program exactly sieves the arithmetic progression `z(k) = n₀ + Mk − x` through the integer square root of its largest residual. For a prime divisor `p` of `M`, the gcd condition excludes divisibility for the entire progression. For every other prime `p`, the program solves the unique residue for `k mod p` and marks multiples with `z(k) ≥ p²`. This preserves the prime residual `z(k) = p` and marks every composite at its least prime divisor. All chosen shifts are eligible at segment start and remain eligible throughout its range.

When the selected rows supply fewer than three primes, the program enumerates the complete eligible original shift set at that integer. This step includes newly eligible shifts and residuals that equal a prime factor of the stride, and applies deterministic seven-base Miller–Rabin in the unsigned 64-bit range. Both passes found at least three shifts at every integer.

## Byte-level evidence

The witness stream has one record per increasing progression integer. Each seven-byte record holds its clipped prime count followed by three different shift indices as little-endian uint16 values. Indices are zero-based in the ascending list of distinct eligible shifts at the segment upper bound. Unused slots, when present in a fixture, contain 65535. Both the first exact pass and the witness-producing replay returned identical clipped histograms, basis counts and fallback counts.

The complete witness stream spans 4,620,430,220 bytes across 167 chunks. The file retains SHA-256 digests for each chunk and each complete segment. The raw multi-gigabyte stream can be regenerated with the supplied source. A second replay reproduced the first 28,000,000 witness bytes of each segment by digest. Independent Python enumeration checked all three prime witnesses and the complete clipped count at 258 sampled integers per segment. Five small fixtures exercise stride-prime equality, shifts becoming eligible during an interval, sieve-only decisions, fallback decisions and both known exact-three examples.

Run `python3 replay.py` with SymPy installed to check all structural receipts and every included fixture. Run `python3 replay.py --full A` to reproduce one complete segment with byte-for-byte comparisons, or use `--full all`. Full replay requires a C++20 compiler and OpenSSL development libraries. Compiler and linker flags appear in the script.
