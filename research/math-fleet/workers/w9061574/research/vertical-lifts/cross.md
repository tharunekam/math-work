# A complete horizontal and a complete vertical for the same seventh power

Let K,L be any two nonnegative integers such that K-L is congruent to 3 or 7 modulo 12. There are infinitely many roots n, coprime to 6, for which 1+n^7 2^k 3^l is composite whenever k=K, l=L, k-l is in {-2,-1,0,1,2}, k-l is 3 modulo 4, or k,l are both divisible by 7. The infinite family contains all sufficiently large members of an arithmetic progression of roots, depending on the prescribed pair.

Here k=K means **every** nonnegative l, and l=L means **every** nonnegative k. The common multiplier is preserved on both entire lines. This gives a partial result for the open two-variable problem.

## Constructing and checking roots

Run `node cross.mjs | diff -u cross-receipt.json -` to check both classes at (K,L)=(3,0) and (7,0). Run `node cross.mjs K L` with any supported pair to calculate its own root and progression modulus. The program rechecks both integer coverings and every translated modular identity at the actual constructed root. Its inputs are `cross-horizontal.json` with 42 congruences [kind,a,e,d] for l, plus the 127-row compact vertical and its parameters. The original five-diagonal input is checked by running `node compact.mjs`.

The horizontal table was obtained by selecting divisors of powers of 3 minus one. Its rows cover the integers by direct recursive prime splitting. There are three reused old divisors, namely 5,7,13. The other 39 are named, pairwise coprime fresh divisors, all coprime to the prior root modulus. The 3-period of each horizontal row is e, and its 2-period divides (d-1) with its full 7-part removed. Both periods are coprime to 7 for the fresh rows.

Write y for the existing base root supporting the full vertical l=49. Given K,L, choose t divisible by 7 and congruent to 49-L modulo its 7-free vertical period P. The script verifies 12|P. On the prime-to-6 part of the previous CRT modulus hold n congruent to 6^(t/7)y, and impose n=1 modulo 6. This transports the entire previous vertical to l=L and preserves the previous diagonal assertions.

Since 12|P, the normalized exponent K+t is 4 or 8 modulo 12. At 4 the horizontal old congruences for y are l=1 mod 4 (5), l=0 mod 6 (7) and l=1 mod 3 (13). At 8 their respective phases are 1,4,0. All three phases are obtained by sending l to 10-l, which permutes all the residue classes of the horizontal cover. The 2-orders of the three old divisors divide 12. Thus the shared old congruences agree after adjusting each horizontal residue a to b=a-t if K-L=3 modulo 12, or to b=10-a-t if K-L=7 modulo 12.

For a fresh horizontal modulus d choose u with 7u=1 modulo a common 7-free period of 2 and 3. Prescribe the new root modulo d as -(2^K 3^b)^(-u). Then 1+n^7 2^K 3^b is zero modulo d. CRT combines all 39 prescriptions with the previous root congruences. This construction uses the freedom to assign the fresh residues for the individual target K,L. Its applicability does not require any additional compatibility between the large numerical base-2 and base-3 periods. Properness follows by taking roots larger than the finitely many fixed divisors.
