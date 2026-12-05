# A necessary condition on the leading decimal period of a polynomial-index family

Let P(X) be a rational polynomial with positive rational leading coefficient α, and consider indices n=P(10^k) which are natural numbers. Put x=α²/2. If x is nonterminating, let K be the leading-digit adjacent-difference limit defined in LEADING_DIGITS.md. The following conditions concern all degrees and all lower coefficients.

If a family contains infinitely many exact triangular pairs, then either its leading stream consists of one repeated digit throughout, or its **primitive eventual decimal period is at least 101**. In the second case the least joint denominator v of the two square roots described below has a largest prime at least **56,598,313**, which is a base-10 Wieferich prime. The pure denominator 56,598,313 itself is excluded. The terminating case is already excluded in RIGIDITY.md. In the first case the only normalized positive leading coefficients 1≤α<10 are 4/3, 10/3 and 20/3, and the next nonzero coefficient restriction in LEADING_DIGITS.md applies.

## Proof

For a nonterminating x, polynomial stabilization and the square-value theorem in RIGIDITY.md imply that either K=0 or 8K is a positive rational square. Zero forces the entire infinite significant digit stream to be constant, since its adjacent absolute differences are nonnegative. Suppose 8K is a positive square. Then x=2r² and K=2s² for rational r,s. Advance the decimal point in both numbers by t≥0 positions, beyond the preperiod and far enough that the last digit of the enlarged integer prefix H is the digit just before a new full copy of the primitive repeating word V. Multiplication by 10 preserves the property that the two numbers are a common c times rational squares for c in {2,5}, because 10·2=5·2² and 10·5=2·5².

Let B be the integer of the word V, w its length, Q=10^w−1, and E the word of cyclic differences with each difference aligned to the less significant input digit. The integer prefix of the digitwise transform through the last digit of H is D(H). Reading the remaining decimal places as a geometric series gives the exact rational identities

    10^t x = H + B/Q,       10^t K = D(H) + E/Q.

This convention includes E=Q when the output tail consists entirely of nines. It includes a zero difference stream when V is constant. The canonical expansion of a nonterminating rational x has neither an eventual nine tail nor an eventual zero tail.

If V is a constant digit b, then the last digit of H equals b, and the identities reduce to 10^t x=H+b/9, 10^t K=D(H). The two integers 9H+b and D(H) are therefore the same c times rational squares, since 9 is a square. An integer c(a/d)², with c squarefree and gcd(a,d)=1, has d=1. The constant-upper descent in h2-screen/ConstantUpper.lean, applied to these two integers and the decimal recurrence for D, forces D(H)=0. This contradicts 10^t K>0. Thus even an eventually constant tail cannot work when there was an earlier nonconstant prefix.

When V is nonconstant, the two displayed identities are precisely the simultaneous square-endpoint conditions used in the upper-word screen. Those calculations depend on these two endpoints and their cyclic differences alone. The H2 lower block and its index parameters are absent from their hypotheses. Consequently the exclusions for all words through width 100, the largest-prime restriction, and the pure-prime exclusion apply here as well. Choose v as the least common denominator after writing the two endpoints as c times squares. Taking further aligned decimal shifts preserves its prime-to-ten denominators. A different normalization of α by a power of ten only shifts the decimal places and leaves the primitive tail period invariant.

In particular, all nonsingular rational leading coefficients whose squared leading input x has a decimal period of at most 100 are excluded, regardless of their size or normalized denominator. The denominator census up to 1,000 and this period theorem bound different quantities.

[Constant upper descent and finite period certificate](../h2-screen/README.md) · [Prime and orbit proof with independent arithmetic replays](../h2-orbits/README.md).
