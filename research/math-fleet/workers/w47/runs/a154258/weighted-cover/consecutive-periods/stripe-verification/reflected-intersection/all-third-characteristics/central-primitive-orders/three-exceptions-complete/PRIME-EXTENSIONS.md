# Effective extensions by additional prime divisors

Fix any base (M,a) satisfying PROGRESSIONS.md and any k≥1. There is an explicit finite set of primes outside which one may append **any k distinct new prime divisors, with arbitrary prime powers and arbitrary lifted residues**. Every resulting progression still has positive relative lower density of actual prime-plus-Fibonacci-plus-Fibonacci-square inputs requiring H(n)>c sqrt(log n). The constants may depend on the final progression.

## A certificate from k+1 shifts

Work first at even base L=M, or separately on each parity of L=2M when M is odd. Choose a locally admissible (s0,t0) on the base residue r relative to L. Set P=lcm(4,π_F(L)), where π_F(L) is the full Fibonacci state period modulo L. For 0≤j≤k put S_j=F_(s0+jP)+F_t0². All these shifts preserve the original indices' parity eligibility and are coprime as residuals r−S_j to L. They are distinct integers because s0≥2 and Fibonacci is strictly increasing on these indices.

Set V=product of (S_j−S_i) over 0≤i<j≤k. An added prime p not dividing V can remove at most one of these k+1 choices for a fixed new residue. Thus at most k added primes leave at least one S_j. Coprimality at each prime implies coprimality at the entire enlarged modulus, whatever the exponents. For odd original M, using the product of the two parity witnesses' V values gives one certificate for both parity lifts. In particular all added primes exceeding the largest difference work.

## A certificate independent of the base residue or witness

One can alternatively use only L and k. Put A=lcm(1,2,…,2k). If each added odd prime avoids 5 F_(AP), the same conclusion holds simultaneously for **every locally admissible base residue**. This statement applies to arbitrary locally admissible bases, and the regular-plus-three theorem ensures every base residue covered here is locally admissible.

For p≠2,5 choose the two distinct roots alpha,beta in the splitting field of x²−x−1, with beta=−1/alpha. Since P is even, beta^P=alpha^(−P). If alpha^P had order e≤2k then e divides A, whence alpha^(AP)=beta^(AP)=1 and p divides F_(AP). For an added p under the hypothesis the 2k+1 values z_j=alpha^(s0+jP), 0≤j≤2k, are therefore distinct. The index parity stays fixed. For any target Fibonacci residue R, Binet gives a quadratic equation for z_j:
```
z_j² − (alpha−beta) R z_j − (−1)^s0 = 0.
```
Thus at most two j attain R modulo p. With t0 fixed, this also bounds the number of j attaining the forbidden shift residue. Even after all k removals one of the 2k+1 indices remains, proving local admissibility for every lift. The original primes dividing L impose no other requirements. The same L,P work for both classes when the original modulus is odd.

For **one** additional prime it suffices that p does not divide 5F_P. Indeed alpha^P of order 1 or 2 would have alpha^P=beta^P=±1, forcing p|F_P. The same three consecutive lifts then suffice. Hence a fourth exceptional characteristic can cause a new obstruction, over any fixed qualifying base modulus L, only if it divides 5F_P. All exceptional characteristics here are greater than 5.

## Applying the density criterion

Choose an escaping shift on the enlarged even modulus, or on each parity enlargement for an odd modulus. Its residual is coprime to all old and all new prime divisors. The cited even-modulus criterion now gives the positive lower densities and square-root logarithmic minimum simultaneous witness height exactly as in PROGRESSIONS.md. The squared index t0 may remain fixed in the positive-density witness family. The fixed-base construction is a local support theorem and leaves A154258's pointwise prime claim open.
