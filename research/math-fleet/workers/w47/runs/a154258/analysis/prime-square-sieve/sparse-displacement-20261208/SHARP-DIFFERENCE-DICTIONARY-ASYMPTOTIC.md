# Sharp fourth-power asymptotic for the entire Fibonacci displacement dictionary

This supplies the exact leading coefficient in the stabilized full-shell dictionary used by the independent H2 analytic bounds (862b1f7c66c6ecc49cca70504ef9d74cbb0d2ca4 and e0cf229ffd0851a565b2a10a9400141f1fa208ab). It shows that the fourth power in the union over displacements is intrinsic to the complete dictionary, rather than a loose counting exponent. It does not assert that every displacement can be a prime witness.

Let alpha=(1+sqrt(5))/2, beta=-1/alpha, and

    S={F_s+F_t^2 : s,t>=2, not (3|s and 3|t)}.
    D_B=(S-S) intersect [-B,B],    H=log_alpha B.

For B tending to infinity,

    |D_B| = (16/81) H^4 + O(H^3),
    |{d in D_B : d even}| = (8/81) H^4 + O(H^3),
    |{d in D_B : d odd }| = (8/81) H^4 + O(H^3).

All constants in the O terms are absolute. In particular, the same leading 4th power holds after retaining only the even displacements relevant to odd prime roots and summands.

## 1. Upper bound with the sharp exponent cutoff

Use the proof of FULL-SHELL-DIFFERENCE-STABILIZATION.md, choosing T to be the least integer with alpha^T>14(5B+11), instead of the earlier more conservative condition (3/2)^T>14(5B+11). The argument is unchanged: it uses alpha^T>14(5B+11), which follows directly from the new definition. Thus T=H+O(1).

In that proof the four quantities bounded before any conversion to Fibonacci indices are the EXPONENTS s,i,2t,2j. Each uncompressed exponent is <=T+4G (G=12); each compressed exponent is <=15+3G. Hence every d in D_B has a witness with all four exponents <=H+C for a fixed absolute C. The compression preserves index residues modulo 3 and the square-index residues modulo 6, so preserves eligibility and the parity of each shift.

The number of index pairs (s,t) with 2<=s<=H+C, 2<=2t<=H+C and eligible parity is (4/9)H^2+O(H), since the unfiltered rectangle has H^2/2+O(H) points and the proportion of pairs not both multiples of 3 is 8/9 up to boundary error O(H). More precisely, each of the two allowed shift parities has (2/9)H^2+O(H) pairs:
- even shift: both indices are not multiples of 3, proportion 4/9 of the rectangle;
- odd shift: exactly one index is a multiple of 3, also proportion 4/9.

The number of ordered pairs of eligible index pairs is at most (16/81)H^4+O(H^3). For even differences only equal shift parities are counted, and for odd differences only opposite parities; each gives (8/81)H^4+O(H^3). Every actual displacement has such a bounded witness, so these are valid upper bounds for DISTINCT d even in the original unbounded dictionary.

## 2. Generic four-exponent tuples inject into signed differences

Fix M0=30, G=12 and S0=7G=84. Consider tuples (s,t,i,j) of two eligible index pairs for which all four exponents E=(s,2t,i,2j) lie in [M0,H-C0] for a fixed positive constant C0, and all mutual exponent distances within this tuple exceed S0.

Associate

    d=F_s+F_t^2-F_i-F_j^2,
    W= sqrt(5) alpha^s + alpha^(2t) - sqrt(5) alpha^i - alpha^(2j).

Binet and 5F_t^2=L_(2t)-2(-1)^t give Tr(W)=5d+2((-1)^t-(-1)^j). The following proves injectivity among ALL these generic tuples, including across the two parity types.

Suppose two such tuples give the same d and let V=W-W'. V is a sum of at most eight labeled monomials with coefficients in {+sqrt(5),-sqrt(5),+1,-1}. Each is an algebraic integer in Z[alpha]. For every nonzero subexpression U made from these eight labeled terms, if its minimum exponent is M and maximum exponent is L0, then

    |conj(U)| <= (4 sqrt(5)+4) alpha^(-M) < 13 alpha^(-M),
    |U| < 13 alpha^L0,
    |U| > alpha^M/13.

The last inequality is the integer norm bound. The trace of V has absolute value <=8 because d=d'. Hence |V|<=8+13 alpha^(-M0)<21. If V is nonzero its norm bound gives |V|>alpha^M0/13>21, a contradiction. Thus V=0.

Sort the eight labeled exponents and split at every gap >G. Every resulting cluster has zero sum: at any split, if the upper part has nonzero sum, then its magnitude is >alpha^M/13, whereas the magnitude of the lower part is <13 alpha^L0. Since alpha^(M-L0)>alpha^12>169, these cannot cancel. Induct on the number of splits. Each cluster has diameter <=7G=S0. The separation hypothesis within EACH original tuple therefore permits at most one term from W and at most one from -W' in any cluster. A zero cluster must have exactly two terms, one from each tuple.

If c alpha^e=c' alpha^e' for coefficients c,c' in {+sqrt(5),-sqrt(5),+1,-1}, their signs agree since alpha>0. If one coefficient has magnitude sqrt(5) and the other 1, taking algebraic norms would give a ratio of absolute norms 5 or 1/5, while the norm of alpha^(e-e') has absolute value 1; impossible. Thus they have equal magnitude and sign and e=e'. The four signed coefficients identify the four labels uniquely, so all indices of the two tuples coincide. This proves injectivity.

## 3. Lower bound and parity coefficient

Choose C0=4. The elementary Fibonacci bound F_k<=alpha^(k-1) for k>=1 follows by induction from alpha^2=alpha+1. Thus F_s+F_t^2+F_i+F_j^2<=4 alpha^(H-C0)<B when all four exponents <=H-C0. In particular every constructed signed difference belongs to D_B.

The number of tuples before the within-tuple separation condition is (16/81)H^4+O(H^3), by the same residue count as in part 1; the lower cutoff M0 and upper cutoff change by O(1) and so only affect the O(H^3) term. The discarded tuples with some pair of exponents differing by <=S0 number O(H^3): for each of the six pairs, choose three free exponents (O(H^3)), and then the remaining exponent has at most 2S0+1 choices. This estimate is valid with or without the parity restrictions.

Therefore the generic tuple count is (16/81)H^4+O(H^3), and injectivity proves the matching lower bound. Restricting to equal shift parities gives (8/81)H^4+O(H^3) even displacements; restricting to opposite parities gives the same odd count. Combined with the upper bounds this proves all three asymptotics.

## 4. Meaning and limits

The full signed dictionary has asymptotic coefficient 16/(81 (log alpha)^4) in natural logarithms, and its even half has coefficient 8/(81 (log alpha)^4). The proof is unconditional elementary algebraic number theory and counting. It uses the earlier exact stabilization, but the sharp lower bound and leading coefficients are new here. It is not an estimate for the number of actual prime pairs, and does not show the exponent 1/4 to be an ultimate barrier for ALL analytic methods: it only rules out reducing the dictionary cardinality to a smaller logarithmic power. Any further analytic gain must exploit primality, singular series, reducible polynomial structure, or finer correlations, not a smaller count for the full dictionary itself.

No Lean kernel verdict is asserted. The original A154258 pointwise conjecture and H1/H2 remain open.
