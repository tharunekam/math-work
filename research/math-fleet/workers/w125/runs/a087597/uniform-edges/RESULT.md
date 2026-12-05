# Uniform cyclic differences in an A087597 H2 witness

Let the lower and upper inserted digit blocks of a proposed H2 witness have common width \(w\). Include the edge from the last digit of each block to the first digit of that same block when reading its cyclic absolute differences. If either block has a constant cyclic difference, both do. The upper jump must be **2**. The lower jump must be **1 or 4**, and \(w\) is even.

Write \(d=10^w-1\), let \(j\) be the initial output triangular index in the registered H2 data, and let \(d_j>0\) be its slope in the geometric-sum coordinate. Then \(R=3d_j/d\) is an integer prime to 3. The table gives all necessary residue combinations.

| Lower jump | Upper jump | \(R\bmod 9\) | \(j\bmod 3\) |
|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 |
| 1 | 2 | 7 | 2 |
| 4 | 2 | 2 | 2 |
| 4 | 2 | 7 | 0 |

Every triangular output in the interpolated family is divisible by 3. A lower block with jump 4 must use exactly the three digits \(\{0,4,8\}\) or exactly \(\{1,5,9\}\). Existence of any of the four rows is open. In particular this criterion supplies no H2 witness.

## The two endpoint fractions

The two-endpoint valuation argument is already in [the W125 cross-block analysis](../../../h2-joint/CROSS_BLOCK.md). We spell out the short specialization so the signs and digit orientation can be checked independently.

Set \(q=10^w\) and \(x=q^k\). For either reader \(g\), let \(U,V\) be its cyclic block values at the lower and upper positions. For the input reader these are the little-endian decimal values. For the output reader they are the values of the cyclic absolute-difference words. Let \(L,M,H\) be the integer readings of the lower prefix, intervening fixed block and upper suffix with the boundary digits prescribed by H2. Put \(P=10^{|lo|}\) and \(S=10^{1+|mid|}\). Concatenating the fixed pieces and the two strings of \(k\) repeated blocks gives

\[
 F(x)=L+P\left(\frac{U}{d}(x-1)
     +x\left[M+S\left(\frac{V}{d}(x-1)+xH\right)\right]\right).
\]

In particular the constant term is \(L-PU/d\), and the coefficient of \(x^2\) is \(PS(H+V/d)\). For this channel put \(j_0=i\), \(Y=d_i/d\) on the input side and \(j_0=j\), \(Y=d_j/d\) on the output side. The H2 equations say that \(2F(x)=(j_0-Y+Yx)(j_0+1-Y+Yx)\) at \(x=1,q,q^2\). These distinct values determine a quadratic polynomial. Its constant and leading coefficients therefore give

\[
 (j_0-Y)(j_0+1-Y)=2(L-PU/d),\qquad
 Y^2=2PS(H+V/d).
\]

Write \(Y=A/b\) in lowest terms. The reduced denominator of each left-hand side is \(b^2\). Indeed, both \(bj_0-A\) and \(b(j_0+1)-A\) are coprime to \(b\). Since \(d\) is coprime to 2 and 5, the scalars \(2P\) and \(2PS\) preserve reduced denominators of fractions with denominator dividing \(d\). Integer translations preserve them as well. Thus **both \(U/d\) and \(V/d\) have reduced denominator \(b^2\)**. This applies separately to the input and output channels.

## Constant edge words

A width-\(w\) edge word has repeated digit \(c\) precisely when its fraction is \(c/9\). This includes \(c=0,9\). If one output fraction has this form, its reduced square denominator divides 9. The other output fraction lies in \([0,1]\) and has that same denominator, so it equals \(c'/9\) for another decimal digit. Uniqueness of the fixed-width base-ten representation of its numerator yields a constant edge word.

Any closed digit walk with positive constant jump has even width. On its residue class modulo the jump, successive digits move by one place up or down, changing the parity of that place at every step. If its alphabet has only two digits, say \(s,t\), they alternate. The input fraction, in one of the two orientations, is \((s+10t)/99\). Its numerator is congruent to \(s-t\) modulo 11, a nonzero residue. Its reduced denominator has 11-adic valuation exactly one. The input-channel square-denominator identity rules this out. A jump of at least 5 always gives exactly two digits in the walk, since no digit has both neighbors at such a distance in \(\{0,\ldots,9\}\).

If the common output denominator is 1, the upper edges are either all zero or all nine. Zero would make the upper input block constant, excluded by the [kernel-checked exact H2 equivalence](../receipts/hosted-canonical-h2-7e3ea710.json). Nine forces the two-digit alternation just excluded. Hence the common reduced denominator is **9**, and \(Y=R/3\) with \(3\nmid R\). This also excludes a constant lower input block directly, since all its cyclic edges would be zero.

## The directed residue table

Write \(c\) for the lower jump and \(c'\) for the upper jump. The output endpoint equations become

\[
 R^2=2PS(9H+c'),\qquad
 (3j-R)(3j+3-R)=18L-2Pc.
\]

The powers \(P,S\) of ten are 1 modulo 9. Modulo 3, the first identity gives \(c'\equiv2\pmod3\), and the second gives \(c\equiv1\pmod3\). Excluding jumps at least 5 leaves \(c'=2\) and \(c\in\{1,4\}\). Modulo 9 the first identity now reads \(R^2\equiv4\), which gives \(R\equiv2,7\). Substitution into the second gives the four rows displayed above.

Since \(9\mid d\), \(d_j=(d/3)R\) is divisible by 3. In fact \(v_3(d_j)=1+v_3(w)\). For \(3\nmid t\), the geometric sum gives \(v_3(10^t-1)=2\). Each additional factor of 3 in the exponent contributes exactly one because \(z^2+z+1\equiv3\pmod9\) for \(z\equiv1\pmod9\). All interpolated output indices are \(j+d_j(1+q+\cdots+q^{k-1})\), hence congruent to the same \(j=0\) or \(2\) modulo 3. Their triangular values are multiples of 3.

For jump 4 each component of the possible-digit graph has at most three vertices. The only three-vertex components are \(0,4,8\) and \(1,5,9\). A strict walk must visit at least two digits, and the two-digit case has already been excluded. This proves the alphabet assertion.

## Lean verification

[UniformResidues.lean](UniformResidues.lean) proves the directed table from the two cleared integer endpoint equations, the even-width assertion, two-periodicity for jumps at least five, and the jump-four alphabet classification. [AlternatingDenominator.lean](AlternatingDenominator.lean) proves that any integers satisfying \(99u=(s+10t)v^2\) for distinct decimal digits \(s,t\) have both \(11\mid u\) and \(11\mid v\). Both modules passed Lean 4.33.1 with warnings treated as errors. The [native receipt](native-verification.json) records source and object hashes, commands, exit status, and the complete axiom output for all six public lemmas. The word-reading and rational endpoint specialization above is a mathematical proof.

## Finite replay

Run `node replay.mjs` in this directory. The [independent regression](replay.mjs) uses exact integer arithmetic for 32,865 reduced-rational endpoint cases, checks every one of the 18 unit-slope and seed classes modulo 9, and enumerates all 15,318 pointed constant-jump decimal walks of widths 1 through 12 with their cyclic closing edge. The proof above covers every width.
