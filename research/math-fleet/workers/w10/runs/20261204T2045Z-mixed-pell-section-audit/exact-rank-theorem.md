# Exact classification on the mixed Pell conic

For the coefficient triple ((t−1)/4,t,(9t−1)/4), t=z², W²−27z²=1 with odd z>0 and W>0, exactly two fixed rational functions x∈Q(z,W) give a positive integer square mark at infinitely many such integral parameters:

    x=3,                     y=(3t+1)W/4,
    x=36t−12,                y=(3t−2)(6t−1)(9t−2).

Both give integer square marks at every positive admissible parameter z≥5. The powers of 26+5√27 with odd positive exponent give infinitely many. The mathematical restrictions and data concern fixed formulas, so separate exceptional marks on an individual fiber remain possible.

## Reduction to exact rational matrices

The companion height-and-squareclasses.md proves regularity, d≤34, even d, and just two possible squareclass masks. Use its u,h,A,L_i and pole order d. For a solution of pole order d, write Y=Y2 and M=d+2. Then L1=A^α Y1², L2=A^αY², L3=Y3², α=0 or 1, with Y monic and all Y_i units modulo the irreducible h=u²−27. All three are polynomials in u. Put

    s1²=1−h²/(4(h+27)),
    s3²=(9−h²/(4(h+27))) (h²+12h+324)^α.

Take in Q[[h]] the square roots s1(0)=1 and s3(0)=3·18^α. Substitution into the numerator equations gives

    Y1²−s1² Y² ≡ 0 mod h^M,
    Y3²−s3² Y² ≡ 0 mod h^M.

For example L1−((4u²−h²)/(4u²))L2 is (4−(4u²−h²)/(4u²))h^M, and the third relation follows identically with 36u²−h². The rational functions appearing here have denominators prime to h. The two possible signs at the roots of h agree by conjugacy: the ratios reduce to ±1 or ±3·18^α in the field Q[u]/(h), all rational constants. One global sign may be chosen for each Y_i. The other signed factor is then a unit, leaving the necessary congruences

    Y1 ≡ s1Y mod h^M,          Y3 ≡ s3Y mod h^M.

Every polynomial in u writes uniquely P(h)+uQ(h) with P,Q rational polynomials. This is also a direct-sum decomposition modulo h^M. Since s1,s3 are scalar series in h, the even and odd channels decouple over Q. In the channel with parity e=0,1, the coefficient polynomial for Y and Y1 has degree at most floor((M−2α−e)/2), and for Y3 at most floor((M−e)/2). The high coefficients above these bounds in s1P (or s1Q) and s3P (or s3Q) through h^(M−1) must vanish. They form an explicit rational matrix on the coefficients of P or Q. The entire process uses necessary congruences, so a nonzero vector alone is not a proof of a section.

The independent script exact_rank.py computes series coefficients using the ordinary square-root recursion. It scales every matrix row to primitive integers and computes its rational nullspace with SymPy DomainMatrix. There are 34 degree/mask cases and 68 parity-channel matrices, each with at most nineteen columns. No finite-field rank or lifting step is used.

For even d=4,…,34 every matrix has full column rank except the even d=6,α=0 case. Its one-dimensional kernel, after monic normalization, yields

    Y=h⁴−160h³−3168h²+62208h+839808.

Reconstruct x=(A^αY²−h^M)/(4(h+27)h^d) and substitute h=54/(W−1). This gives x=16(W²−16)(2W²−29)(2W²−5)/243. At z=5, W=26 it gives x=77,443,520 and 1+ax=464,661,121=21,556²−15, lying strictly between consecutive squares. Case α=0 requires this factor individually square. Hence this unique necessary candidate fails.

For d=2,α=1 both matrices have full rank. For d=2,α=0 only the even channel survives; the kernel is spanned by h² and h+27. Monicity gives Y=h²+k(h+27), so x=k/2+k²t/16. Since it has pole order two, k≠0. If k≠8 the first square factor 1+(t−1)x/4 is a quadratic in t nonzero at t=0. A square in Q(√t,√(27t+1)) with nonzero base value belongs to one of the squareclasses 1,t,27t+1,t(27t+1). Its even degree excludes the middle two, and its value at zero excludes the fourth. Thus it must already be square in Q(t). Its discriminant vanishes, giving (k+8)²=256 and k=−24 or 8. For k=8 one gets x=4+4t; the third factor t(9t+8) has odd order at −8/9, outside the branch set, so fails. For k=−24 the positive section x=36t−12 satisfies all identities.

For a positive constant x=q the three factors have simple roots 1−4/q, −1/q and (1−4/q)/9 in t. Three distinct roots cannot all lie in the two finite branch values 0 and −1/27. Coincidence requires q=3,4,−5. The q=4 case leaves the simple root −1/4, and q=−5 is negative. The factorization at q=3 is the displayed square. This completes all cases. The square-function-field result and the infinitely many intermittent integral square values coincide here by the separate height and parity proof.

Original mixed-Pell construction and independent modular rank implementation are by the scout agent. This exact rational replay independently establishes every matrix rank and exceptional candidate. No new six-mark integer witness or Lean proof of the root problem is claimed.
