# A226014 on every published base-2 pseudoprime below 10^15

The Feitsma–Galway table as distributed by Dana Jacobsen contains 1,801,533 base-2 Fermat pseudoprimes below 10^15. No entry satisfies both the registered decimal-period condition and either of the two subsequent alternatives. This covers numbers having any number of prime factors. It also excludes every balanced doubling-orbit counterexample to the first alternative below 10^15. Indeed if the period is d and exactly half the residues are odd, n−1=2^x(d/2) implies d divides n−1, so n is a base-2 Fermat pseudoprime.

All 264,277 entries with 10^(n−1) = 1 modulo n were checked for n+1 a power of two. For the cycle alternative, write s for the odd part of n−1. The true first return c is the number of odd least positive representatives in the multiplicative orbit of 2. A candidate c must be s times a power of two, and 0<c<d. An exact upper bound for d at most s eliminates 264,265 entries. The Fourier bound in prime_powers_and_carmichael.md eliminates two more. The remaining ten counts were obtained exactly. None has the required ratio.

To count c using the binary expansion of 1/n, start with residue r=1. Doubling replaces r by 2r modulo n. The new residue is odd precisely when the step emitted a 1 during binary long division. After d steps the residue returns to 1, so the weight of this length-d binary word is c. The program generates the word in blocks with integer divmod. This uses bounded memory even for a period exceeding two billion.

For n=405585308418049, both binary long division and an independent C++ step-by-step traversal give d=2062913556 and c=1031451316. The remainder of n−1 on division by c is 84843160. The independent program starts at 1 and stops at its first return without using the reported period as input.

## Reproduction

Download psps.txt from https://ntheory.org/data/psps.txt. Run `python3 base_two_table.py psps.txt`, then compile `g++ -O3 -std=c++17 independent_orbit.cpp -o independent_orbit` and run `./independent_orbit`. The Python run checks strict increasing order, every row's base-2 congruence, the table size, and the input file's SHA-256 in the output. The paper argument depends on the cited table's completeness. The checks and count results are reproducible, and do not resolve the original conjecture outside this class.

Data provenance and tabulated counts are posted at https://ntheory.org/pseudoprimes.html and https://www.cecm.sfu.ca/Pseudoprimes/.
