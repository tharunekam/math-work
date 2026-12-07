# Even stationary seeds in positive collision families

## Statement and scope

For finite sets of positive integer exponents write
\[
 W_d(U)=\sum_{I\subseteq U}(d)_{|I|}\prod_{e\in I}2^e.
\]
The completed certificate below excludes \(W_1(C)=W_3(B)\) whenever
\[
 c=|C|,\ b=|B|\text{ are positive and even},\qquad
 c\le2b+4,\quad b\le2c-2,\quad \min(c,b)\le64.
\]
There is no upper bound on any exponent and no adjacency hypothesis on these stationary supports.

This is a new even/even seed census. Earlier all-height odd-cardinality censuses do not establish its input cases. The excluded difference \(c=b+2\) is instead the previously proved, parity-free canonical theorem of @YizhiJiao; the modulo-three exclusion is also prior work. The computations below begin only after these existing exclusions.

[OddMovingCounts.md](OddMovingCounts.md) proves that every nonconstant positive affine collision family has odd moving populations. In the registered odd/odd problem its stationary populations are therefore even. The direct and reciprocal comparisons give
\(c<2(b+3)\) and \(b+2<2(c+1)\), hence the displayed strip. The earlier empty-base result excludes the case where both stationary supports are empty; equality excludes exactly one being empty. Thus every such family has
\[
                         |C|,|B|\ge66.
\]
This bounds the stationary part uniformly in the number and multiplicities of moving velocities. It does not exclude all positive affine families, and it does not exclude isolated numerical configurations in @kamijyojapan's registered H1.

## Finite leading reduction

For \(|U|=r\le q\), put
\[
 A_q(U)=\sum_{i=0}^r\frac{e_i((2^{-e})_{e\in U})}{q^{\underline i}}.
\]
Complementing each subset gives exactly
\[
 W_d(U)=(d)_r\,2^{\sum U}A_{d+r-1}(U).
\]
At the first occupied exponent \(R\), \(W_d(U)-1\) has valuation \(R\) when \(d=1,3\). An equality therefore gives a common least exponent and a common least weight \(M=2^R\), \(R\ge1\).

The reciprocal sum is strictly less than \(2/M\), while its least mark contributes \(1/M\). Since
\(i!\,q^{\underline i}=\prod_{t=1}^i t(q-t+1)\ge q^i\), one has
\[
 1+\frac1{qM}\le A_q(U)<\frac{qM}{qM-2}.
\]
The upper denominator is positive because \(q\ge2\).

Put \(p=\min(c,b+2)\), \(q=\max(c,b+2)\), and
\(F=(p+1)\cdots q\). The canonical case \(c=b+2\) is omitted. Both endpoints are even and differ by at least two, so \(F\) has an odd divisor and is not a power of two. Equality requires
\[
                       2^H A_p=F A_q.
\]
Only the two integers \(H=\lfloor\log_2 F\rfloor,\lfloor\log_2 F\rfloor+1\) are possible, since each normalized moment lies in \([1,2)\). With \(K=2^H\), necessary tests are
\[
 pM|K-F|<2\max(K,F),
\]
\[
 K(pM+1)(qM-2)<FpqM^2,\qquad
 F(qM+1)(pM-2)<KpqM^2.
\]
The first test bounds \(R\), and every operation here is integer arithmetic. No floating-point logarithm is used. The independent generator enumerates the cardinalities in the opposite nesting order and computes factorial quotients directly.

For completeness, reduction modulo three gives
\[
 W_1(C)\equiv1+s+s^2-c,\quad s=\sum_{e\in C}2^e\pmod3,\qquad
 W_3(B)\equiv1\pmod3.
\]
Therefore \(c\not\equiv1\pmod3\). This filter does not assume that \(c\) is odd.

## Search over all future exponents

Start both prefixes with their common exponent \(R\). At the next exponent \(e\), adding that mark changes \(W_1\) by
\(2^eW_2\) and changes \(W_3\) by \(3\cdot2^eW_4\). Both multipliers are odd. Once the preceding bits agree, precisely the two choices
\[
 (s_e,t_e)=(0,\epsilon),(1,1-\epsilon),\qquad
 \epsilon=\operatorname{bit}_e(W_1(C_{<e})-W_3(B_{<e}))
\]
can continue the equality. A side that has used all its prescribed marks must take zero.

The normalized equality also fixes the exponent-sum difference:
\[
 \sum C-\sum B=
 \begin{cases}H-1,&c<b+2,\\-H-1,&c>b+2.\end{cases}
\]
If one side is full, the other side's remaining \(r\) distinct positions have sum at least \(re+r(r-1)/2\). This gives another exact pruning test.

The future reciprocal mass of \(r\) distinct exponents at least \(e\) is at most
\[
                     2^{1-e}(1-2^{-r}).
\]
The partial derivative of \(A_q\) with respect to one reciprocal weight is \(A_{q-1}/q<2/q\). For \(q=2\) the other support has at most one mark and the same strict bound follows directly. Therefore the full normalized moment belongs to its current prefix interval plus a one-sided interval of length at most
\[
                      \frac2q\,2^{1-e}(1-2^{-r}).
\]
All mantissa factors multiply this tail bound as well. The test keeps a branch unless the resulting outward intervals are disjoint. These bounds include marks at arbitrarily large exponents.

## Integer enclosures and independent reconstruction

The primary implementation uses shifted normalized rows. Initially row \(j\) is the floor of its mantissa times \(2^P/q^{\underline j}\). Inserting exponent \(e\), in increasing row order, adds the old next row shifted right by \(e\). Every row remains a lower bound. If \(r\) marks have been inserted, each accumulated rounding error is less than \(3(r+1)\): the error propagation is multiplied by factors \(1+2^{-e}\), whose product is less than \(\exp(1)<3\). The implementation allows \(4(r+1)\) units.

Terms beyond row \(J\) contribute less than \(4\cdot2^P/((J+1)!)^2\), including a mantissa less than two. This is below one in every recorded configuration. An extra outward unit covers that tail when \(r>J\). Raw moment rows are computed modulo the recorded binary precision; the omitted elementary-symmetric degrees have minimum exponent sum already larger than that precision.

The second program instead updates elementary-symmetric coefficients in descending order and computes normalized moments from their falling-factorial denominators. Its raw parity is independently reconstructed from the ordinary/rising factorial coefficients. Its larger error allowance covers every division and the final mantissa scaling. The programs also reconstruct selected primary prefixes as exact integers and rational numbers, rather than comparing only their branch counters.

A depth or node-budget exit is always recorded as **open**. A completed theorem requires zero open prefixes, and no earlier truncated pass is described as complete.

## Actual completed receipt

| Check | Cardinality pairs | Leading cases | Nodes | Largest next exponent | Open prefixes |
|---|---:|---:|---:|---:|---:|
| Primary, 104-bit enclosures, depth 60 | 1,120 | 41 | 19,067 | 60 | 161 |
| Independent full-root replay, 320-bit enclosures, depth 320 | 1,120 | 41 | 30,965 | 123 | **0** |

The primary pass is explicitly partial. The independent program regenerates and searches every leading root, closing all of them; it does not assume that the primary frontier is complete. Both generators remove 32 canonical count-difference cases and 373 modulo-three cases. The primary also passed 81 exact prefix moment/rational reconstructions.

The theorem in this version uses only this completed cap 64 replay. A separate cap 1000 run covers 251,500 cardinality pairs and 872 leading cases, but its deeper checks are still in progress. Its sources are included as a working checkpoint, with no cap 1000 theorem claimed.

The source and receipts preserve the complete leading input list or its deterministic generator, every final row, the rounding parameters, and the unresolved-prefix count. They use only Python's standard library and standard C++17. This is exact mathematical/computational evidence, not a new Lean kernel acceptance.

## Attribution and registered boundary

The original target and adjacent-support reduction retain @kamijyojapan's authorship. The parity-free count-difference-two theorem is @YizhiJiao's [canonical predecessor](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R2.lean), theorem \(\texttt{no_equal_prime_factor_count_collision}\). The modulo-three obstruction and normalized moment/prefix methods precede this census.

The new result is the explicit all-height even/even stationary-seed exclusion in the stated strip. It supplies a necessary condition for every registered positive affine ray. The original unrestricted H1, including isolated configurations and larger stationary bases, remains open.

## Reproduction

With Python 3 and a C++17 compiler available, run:

```sh
python3 verify_even_stationary_seeds.py 64
python3 replay_even_stationary_seeds.py 64
```

The first command compiles `even_seed_primary.cpp`. The second command uses only Python's standard library. The separate `*_wide` files are the working cap 1000 checkpoint; their POSIX driver reserves sufficient stack for its larger fixed-width states. They are not used to claim a completed larger theorem here.
