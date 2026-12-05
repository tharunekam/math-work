# Axis atlas and all prime-power denominator exclusion (checkpoint 35)

The registered root remains UNSOLVED. No root Lean checker, PR, receipt or landing exists. The computations below are exact finite family exclusions, with a separate ordinary arithmetic lemma extending the denominator scope to all prime powers. The finite atlas is not an exhaustion of rational grids. Do not interpret an all-height result within this atlas as a global proof.

## Complete atlas with a modular axis

Use the previously kernel-checked additive-grid reduction and CubeGridResidueCollision.local_bounds / axes from checkpoint 33. The cubic residues mod 9 are {0,1,8}; every nonzero translate intersects this set in at most two elements. Consequently a 3x3 additive grid has two rows or two columns with the same cube residue mod 9. Transpose if needed, and order these columns by their positive difference. All three parallel pairs have the same positive gap divisible by 9. In integer roots this is exactly equality of root residues mod 3.

The C++ generator enumerated every 1 <= a < b <= 60000 with a = b mod 3: 599,970,000 pairs. The 16 disk buckets use (gap/9) mod 16. Gap < 60000^3 < 2^48 and a < 2^16, so (gap << 16) | a is lossless; sorting and grouping cannot split an equal gap. The 599,479,405 distinct gap groups include 14,206 of multiplicity at least three (maximum five). Their 15,553 unordered triples all have six distinct roots. Dividing each by its common integer gcd and deduplicating the ordered rows gives 3,399 primitive strips, 2,739 of which retain gap 0 mod 9. Minimum of the maximum roots is 34; maximum is 59,962. Every primitive positive distinct strip of root height <= 20,000 is included, even if its gap is not a multiple of 9 (multiply all six roots by 3 before enumeration). Larger strips are included whenever their gap is 0 mod 9. The generated TSV is not stored in this checkpoint; its SHA-256 is e4c7de47271cc95dce403b4a8d4bfa7cbbc778a8c9eac88150cb353eb4a35745 and the generator recreates it exactly. The independent Python audit checks every strip and reproduces the complete 1,000-root atlas of 29 primitive strips using a different dictionary enumeration.

## Exact numerator enumeration for bounded common denominator

For a primitive strip with ordered lower-column roots a < b < c, define D=b^3-a^3 and E=c^3-a^3. A positive rational third column, in reduced common denominator q, has numerators x<y<z satisfying y^3-x^3=D q^3 and z^3-x^3=E q^3. For h=y-x>0, necessarily h divides D q^3 and h^3<D q^3. Conversely the identity

    4 D q^3/h - h^2 = 3 (2x+h)^2

recovers every positive integer pair by an exact square test, positivity and parity. Enumerating these divisors is exhaustive for fixed q, with NO bound on the numerators. The two factors of D have maxima below 120000^2; the trial prime table is sufficient. The 128-bit bounds are safe for q<=2048 (D,E<60000^3, d=D q^3<2^81, x<sqrt(d/3), and x^3+E q^3<2^128). Floating square/cube estimates are adjusted against exact integer powers; all decisions are exact. The modular filters are counted, but the program also checks the exact remaining cube even when the filters reject it.

All 6,961,152 strip/q combinations with 1<=q<=2048 examined 4,146,620,326 bounded divisors. There were 14,305,800 positive pairs, 13,922,304 of them the two old columns. The remaining 383,496 pair presentations have eight distinct roots (not necessarily distinct rational grids, because a pair can repeat at larger q). Exactly 337 passed the twelve modular filters. No nontrivial positive cube closure at reduced common denominator was found; all nine-distinct hits are zero. Both old columns are excluded from the candidate set. The raw complete stdout is reconstructed byte-for-byte by reconstruct.py from counts.bin.xz; its SHA-256 is 4e12602ba31a1d3860522e806cc97f5176491896c39ee23b59b9e7b0a92b5b62. The Python audit independently recomputes all arithmetic on 29 distinct denominator values over all 3,399 strips, including values with modular survivors, and on ten denominators for the small atlas.

As a finite consequence, there is no full grid with nine positive distinct integral roots all <= 60,000. Indeed the modular axis selects an enumerated six-root strip. If g is their gcd, its primitive maximum is >=34, so g<=floor(60000/34)=1764. The remaining column after division by g has reduced common denominator dividing g, hence <=2048. This consequence uses the checked grid equivalence and the finite atlas, not a new all-height global theorem. We do not claim priority over any overlapping earlier bounded searches.

## New all-height denominator restrictions

Write q=q_I q_S, where q_I contains the full powers of 3 and of primes p=2 mod 3, and q_S contains primes p=1 mod 3. For every p|q, the three numerators x,y,z are p-adic units: if p divided one, the two cube equations would imply it divides all three, contradicting gcd(q,x,y,z)=1.

For p=2 mod 3 the cube map on F_p is injective, so x=y=z mod p. The quadratic factor y^2+xy+x^2 is a unit at p (it is 3x^2 mod p), hence v_p(h)=3v_p(q)+v_p(D). For p=3 the same congruence holds modulo 3, and y^2+xy+x^2=3x^2+3xh+h^2 has valuation exactly 1 because 3|h and 3 does not divide x. Thus v_3(h)=3v_3(q)+v_3(D)-1. In particular h>=q_I^3/3, whereas h<q D^(1/3). This implies the necessary inequality

    q_I^2 < 3 q_S D^(1/3).

The same reasoning with z-y gives the corresponding inequality with E-D. For q_S=1 and D<60000^3, q^2<180000, so q<=424. Together with the exact bounded denominator enumeration this excludes every denominator supported only on 3 and primes 2 mod 3, at all heights, for every strip in this atlas.

Now suppose q=p^e with p=1 mod 3 and q>2048. If any two numerators are congruent mod p, the quadratic factor of their cube difference is a p-adic unit; hence their difference is divisible by q^3. But every positive difference of two numerators is strictly less than q*60000 (cube difference is <q^3*60000^3). Since q^2>60000, this is impossible. Thus the three roots are pairwise distinct mod p, and their differences are units mod q^3. They are roots of T^3-x^3 modulo q^3. Subtracting the product (T-x)(T-y)(T-z) leaves a polynomial of degree <=2 with three roots; its Vandermonde matrix is invertible because all pairwise differences are units. The polynomial vanishes identically and x+y+z=0 mod q^3.

Therefore z>=q^3/3. With h=y-x, the identity E q^3=(z-x)(z^2+zx+x^2) gives E q^3>=h z^2>=h q^6/9. Hence h q^3<=9E. Since h is coprime to p and divides D q^3, h divides D. In particular q^3<=9E<125000^3. These are necessary bounds for ALL split-prime-power denominators, not heuristic cutoffs. For any qualifying h|D and q, test the same discriminant equation; if needed, the sum congruence specifies at most one z in y<z<x+q*60000 because this interval is shorter than q^3. The exact factorized cube difference avoids overflowing large cubic powers. All square arithmetic fits in 128 bits for the stated range.

The prime-power program generated 5,727 powers of primes 1 mod 3 in 2049..125000. Across all 3,399 strips it enumerated 102,133 bounded h divisors and 46,762,449 (strip,h,q) pairs; 46,705,894 are coprime at the base prime. There were **zero exact square hits** even before the last cube test. An independent SymPy/NumPy/Python audit enumerated the same full candidate set, checked necessary square residues at 24 primes, and tested the 69 survivors by unbounded exact isqrt; zero squares. Thus no reduced common denominator which is a prime power, of any size, can complete any of these 3,399 strips. This is an all-height restriction on the denominator for the finite atlas, not a global impossibility result. The proof of the local denominator inequality is ordinary mathematics; it has not been formalized in Lean. The root remains open for mixed denominators with at least one split prime, and for other primitive strips.

## Reproduce

Use GCC 14.2, Python 3.13, SymPy 1.14, and NumPy. Run in this directory:

    g++ -O3 -std=c++17 -Wall -Wextra gaps.cpp -o gaps
    g++ -O3 -std=c++17 -Wall -Wextra complete.cpp -o complete
    g++ -O3 -std=c++17 -Wall -Wextra primepower.cpp -o primepower
    ./gaps 1000 small > small.json
    ./gaps 60000 run60k > gaps60k.json
    sha256sum run60k/strips.tsv
    ./complete small/strips.tsv 10 small-hits.tsv > small-complete.json
    ./complete run60k/strips.tsv 2048 hits2048.tsv > complete2048.json
    python reconstruct.py counts.bin.xz > reconstructed.json
    cmp reconstructed.json complete2048.json
    python audit.py run60k/strips.tsv small/strips.tsv small-complete.json complete2048.json 1 2 3 4 7 8 16 31 64 127 128 251 256 257 511 512 997 1024 1764 2048 > audit.json
    python audit.py run60k/strips.tsv small/strips.tsv small-complete.json complete2048.json 39 42 62 73 79 97 237 277 291 997 1024 2048 > audit-survivors.json
    ./primepower run60k/strips.tsv 2048 125000 prime-hits.tsv > prime.json
    python prime_audit.py run60k/strips.tsv prime.json > prime-audit.json

All completed computations returned exit status 0; empty witness files are recorded. The first 60k attempt hit a tool time limit; the complete rerun from scratch finished all sixteen buckets. No root proof, official Lean verdict or upstream research-fragment PR was created. No external Magma upload or desk research payload was sent. The next mathematical direction is mixed denominator primes, using the q_I/q_S bound and simultaneous local differences/sum congruences to select divisor classes rather than simply increasing q.
