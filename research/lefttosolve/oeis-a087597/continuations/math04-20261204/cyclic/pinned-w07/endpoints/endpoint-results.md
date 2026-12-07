# A denominator obstruction for rational affine proofs of A087597

Let D denote the decimal adjacent-difference map. This note studies a possible family of witnesses to the registered infinitude problem. Its conclusions concern the proposed family only.

Suppose z varies through powers of ten, n=(az+b)/c is integral, and m=n(n+1)/2. After a decimal rescaling the leading rational can be written with gcd(a,c)=1, gcd(c,10)=1. Put U=a²/(2c²). When c>1, U has an infinite nonterminating decimal expansion. If its highest significant place is e, with digits u_e,u_(e-1),..., define

    V = sum_{i<e} |u_(i+1)-u_i| 10^i.

Then D(m)/z² tends to V. Every fixed finite prefix of m/z² eventually matches the prefix of U, since U is nonterminating, and the effect of the remaining digits tends uniformly to zero. A positive rational affine output index forces 8V to be a rational square. The implication also holds without assuming affine output indices when D(m) is quadratic in z on a fixed progression of the insertion count. Indeed, with y=2j+1, the differences y(k+1)-q y(k) converge by expansion of the square root, where z(k+1)=q z(k). Being integers, these differences eventually stabilize. Hence y is rational affine in z.

If V vanishes and D(m)=Az+C is a nonconstant linear polynomial, then y(k+2)-q y(k) tends to zero and so eventually vanishes. This forces 8C+1=0, impossible since C is integral at 2 (D(m) is an integer and Az tends to zero 2-adically). Bounded D(m) is also impossible for an integral affine index with odd c. A bounded D forces all input digits above a fixed place to coincide. On an infinite subsequence its leading digit and bounded suffix are fixed, so m=d*10^h*z²/9+constant. Comparing the linear coefficient with a(2b+c)/(2c²) gives 2b+c=0, impossible for odd c.

## The finite cyclic denominator test

The remainder immediately after one fractional digit of U is 5a² modulo c². Its subsequent digits form a cycle under multiplication by 10 modulo c². Traverse this cycle to obtain a word w. Form the cyclic adjacent-difference word v, including its wraparound difference, and take its shortest repeating word of length L. If N is the integer represented by that word (leading zeros included in its length), its repeating fractional value has reduced denominator

    d = (10^L-1) / gcd(N,10^L-1).

The factors of the reduced denominator of 8V coprime to 10 are exactly d. Rotation of the cycle, a decimal shift, and any finite prefix do not change these factors since 10 is invertible modulo d. Thus d must be a perfect square. This test exhausts every a in any retained denominator by enumerating 5a² modulo c² for reduced a and visiting each relevant cycle. It does not bound a.

For every c between 3 and 509 coprime to 10, the only surviving modulus was c=3. All three cyclic images for c=3 were zero. For c=9,11,33,99, a second implementation independently exhausted the residue classes a² modulo 20c² and the low-end residues of b(b+c)/2 modulo c².

For c=3 remove all factors of 10 from a; this shifts the decimal point by an even number of places and preserves the rational-square test. For odd a≥5, the first fractional digit t of U differs from its repeating digit d by 5. Write a²=18Q+r with r odd and 5r=9t+d. Then d-t=5(r-2t) is an odd multiple of 5 between -9 and 9. The final nonzero difference digit is therefore 5 in the hundredths place. Hence v₂(8V)=1. For even a≥8 with 10 not dividing a, write a²/2=9Q+r. The last difference in V is a tenths digit h=|Q mod 10-r|. Since r-Q is congruent to a²/2 modulo 5, h is nonzero modulo 5, so v₅(8V)=-1. Neither odd valuation permits a rational square. The remaining reduced values a=1,2,4 give V=0, addressed by the degenerate quadratic argument above.

A second endpoint test comes from C=b(b+c)/(2c²). If c is coprime to 10 then C is a 10-adic integer with eventually periodic digits. D(m) converges 10-adically to the corresponding difference transform D0 of those digits. If the output index is rational affine then 1+8D0 must be a rational square. The finite positive range scans in first.json serve only as a cross-check.

## Reproduction

cycles.py writes complete cyclic results, including counts and period lengths. The two JSONL files cover 3–247 and 249–509. denominators.py computes independent rational endpoints by exact fractions. endpoints.py verifies endpoint convergence on sample parameters and generates bounded comparison data. These are ordinary mathematical computations. No Lean checker was run on this obstruction.

The scan answers neither the existence question at larger reduced denominators nor the registered question about all triangular numbers. A proof outside this approach could use a varying significant prefix or a nonperiodic construction.

## Consequence for the registered H2 certificate

The H2 indices have rational slope di/(10^w-1) with w the common repeated block width. Its leading triangular coefficient U has an eventually periodic decimal of period dividing w because the high block repeats arbitrarily many times after a fixed prefix. Thus c² divides 10^w-1 for the reduced denominator c, which is coprime to 10. If U terminates, c=1.

For w=1 through 60, the largest integer c whose square divides 10^w-1 is 3, except that it is 9 for w=9,18,27,36,45,54, is 33 for w=22,44, and is 21 for w=42. Each possible c>1 is excluded above. The factorization witnesses in width-certs.json use recursive full factorization of p-1 and a Lucas primality witness for each prime p>2.

For a terminating leading coefficient, shift by an even power of 10 to write it as A=2h² with positive integer h. This preserves the square test. Put t=min(v₂(A),v₅(A)) and u=A/10^t. The odd value v₂(A) and even value v₅(A) cannot coincide, so u≥2. If approached from above, the significant decimal of the limit consists of u followed by zeros; if approached from below, it consists of u-1 followed by nines. The last nonzero output digit, at position t-1, is respectively u mod 10 or 10-(u mod 10). If t=v₅(A) is even, this digit is nonzero modulo 5 and v₅(8V)=t-1 is odd. If t=v₂(A) is odd, the digit is 5 and v₂(8V)=t+2 is odd. Hence c=1 is excluded on either side. Together the arguments rule out H2 witnesses of all widths w≤60, including all choices of prefix, suffix and intervening digits. This is an ordinary mathematical obstruction to a proposed certificate; the registered infinitude theorem remains open.
