# Explicit seventh root and common period for every prescribed vertical

For every natural L, one arithmetic progression of roots n coprime to 6 has the following property for all sufficiently large members. With multiplier m=n^7, 1+2^k 3^l m is composite for all nonnegative k,l satisfying at least one of:

* l=L;
* k-l in {-2,-1,0,1,2}, or k-l=3 modulo 4;
* 7 divides k and l.

This finite certificate gives all the numerical data for the arbitrary-L theorem using 127 named divisors. It supersedes the 179-class certificate for computational use. The same root n must be used for all the stated exponent pairs. Other exponent pairs remain outside the theorem.

## Data and replay

From this directory run `node compact.mjs | diff -u compact-receipt.json -`. Node 18 or later suffices. The script reads this directory's two inputs and the earlier `../fifth-cover/c4-verified.json`.

* Each row of `compact-classes.json` is [kind, a, e, d, t], with the two large integers represented as decimal strings. It stands for k=a modulo e, with named proper divisor d and a positive period t of 3 modulo d. The kind records whether the divisor comes from the previous five-diagonal construction or a fresh CRT prescription.
* `compact-parameters.json` records a positive 2,571-digit base root n0, its progression modulus Q, the prime-to-six part H of the old modulus, the common 1,125-digit period P of 3, and the greatest divisor. All these values are independently checked. The checker uses a local t at each row and verifies t divides P. This avoids recomputing a separate power with the full 1,125-digit exponent at every row.

To construct a concrete root for a requested row, run `node instantiate.mjs L`, replacing L by a nonnegative decimal integer. Its JSON contains the first verified root chosen by the constructor, the modulus of its root progression and the nonnegative shift used. The program tests all 127 translated congruences directly before printing a result. `node instantiate.mjs 0` uses the short shift 49, and `node instantiate.mjs 49` recovers the archived base root.

The base root n0 is 1 modulo 6 and coincides with the old seed modulo H. The 114 fresh divisors are pairwise coprime and coprime to the original old modulus. For each fresh row we obtained n0 by prescribing -3^(-7)2^(-ua) modulo d with 7u=1 modulo e, and used CRT. The published checker instead verifies the final integer directly. For every row it checks 2^e=1, 3^t=1 and 1+n0^7 3^49 2^a=0 modulo d. It also checks that d<n0 and that the full integer classes cover k. The 127 rows include 13 old divisors. Composite divisors are equally valid.

The common P is the exact least common multiple of the displayed positive t. It is coprime to 7. Given any L, choose the least nonnegative t0 satisfying t0=0 modulo 7 and t0=49-L modulo P. Let Z=Q/6. Prescribe n=6^(t0/7)n0 modulo Z, and n=1 modulo 6. Since gcd(6,Z)=1, this is one arithmetic progression modulo Q. Make n exceed all the named divisors and the earlier divisors. At the relevant moduli, its factor n^7 sends (k,l) to (k+t0,l+t0) for the base root. This preserves differences and sends l=L to 49 modulo P. Whenever k,l are multiples of 7, 1+n^7 2^k 3^l is 1+A^7 for an integer A>1.

The starting covering was found by restricting a covering of Filaseta, Juillerat and Luckner to one progression, subdividing, then replacing classes by larger containing classes supported by fresh factors from the Cunningham tables. Only the final numbered divisors, direct modular computations, and the prior fifth-cover certificate enter the proof. [Source paper](https://people.math.sc.edu/filaseta/ConsecutiveWDDBrierNumbers.pdf) · [Factor-table provenance](https://github.com/postvakje/Reformatted-Cunningham-Project-tables)
