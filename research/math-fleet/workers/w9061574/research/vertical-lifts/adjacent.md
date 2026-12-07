# Two consecutive protected verticals adjacent to a multiple of seven

For every nonnegative integer L such that 7 divides L or L+1, there are infinitely many positive roots n coprime to 6 for which 1+n^7 2^k 3^l is composite simultaneously on the following sets (with k,l nonnegative):

* the two entire rows l=L and l=L+1;
* the five differences k-l=-2,-1,0,1,2 and the difference class 3 modulo 4;
* the lattice where both k and l are multiples of 7.

The roots for each prescribed pair contain all sufficiently large members of a single arithmetic progression. The finite certificate does not cover all exponent pairs required by the original Erdős problem 203.

## Exact replay

Run `node adjacent.mjs | diff -u adjacent-receipt.json -` from this directory. The two extra residue tables in `adjacent-rows.json` have rows [kind,a,e,d] denoting k=a modulo e and the divisor d. The script also imports the 127 original rows and the explicit previous base root from the compact certificate. Run `node compact.mjs | diff -u compact-receipt.json -` to independently check that input's link to the five-diagonal certificate. All calculations use standard Node.js.

The full receipt contains the actual positive root, the CRT modulus, one common 3-period and the old-root translation for each orientation. The plus construction protects (48,49), using 160 extra rows with nine reused divisors. The minus construction protects (49,50), using 220 extra rows with six reused divisors. The roots have respectively 4,735 and 6,080 decimal digits. The verifier tests the divisibility congruence at every member of **both** full lists and proves total integer coverage by recursive prime splitting.

## Construction and transfer

Write j=+1 for the (48,49) construction and j=-1 for the (49,50) construction. Let y be the previously certified root protecting l=49. The newly discovered covering, before translation, covers all k using old divisors which work with y at l=49+j and fresh divisors. The 2-period e at each new divisor is coprime to 7.

Choose an integer T divisible by 7 that is congruent to j modulo each old or new 2-period, the previous 7-free common period of 3, and a checked 7-free period of 3 at every reused divisor. CRT permits this because all the listed moduli are coprime to 7. Start the new root as 6^(T/7)y modulo the prime-to-6 part of the previous root-progression modulus, and prescribe it to be 1 modulo 6. The old covering now operates at l=49-j and the old members of the new covering operate at l=49.

For a fresh divisor d whose class was a modulo e, put b=a-j modulo e and 7u=1 modulo e. At d prescribe the root as -3^(-7)2^(-ub). This root yields 1+n^7 3^49 2^b=0 modulo d. The script combines these prescriptions by CRT, checks 2^e=1 and a 3-period at each modulus, and tests every initial and new congruence using the computed final root. All its named divisors are proper for the chosen roots.

Finally let W be the common period of 3 in this combined certificate. For the required pair choose the appropriate orientation. Translate the first distinguished row 49-j to a requested row L0 congruent to 49-j modulo 7, with the neighboring target L0+j divisible by 7. Choose t congruent to 49-j-L0 modulo 7W, so t is divisible by 7. On the prime-to-6 part of the combined CRT modulus multiply the root by 6^(t/7), reinstating n=1 modulo 6. Both k-l and the distance between the two rows are preserved. The algebraic grid holds for the resulting seventh power directly. This yields an infinite progression of admissible roots exceeding all fixed divisors.
