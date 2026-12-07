# An all-height even stationary-seed bound through 1000

## Statement and scope

For finite sets of positive integer exponents write
\[
 W_d(U)=\sum_{I\subseteq U}(d)_{|I|}\prod_{e\in I}2^e.
\]
The completed certificate below excludes \(W_1(C)=W_3(B)\) whenever
\[
 c=|C|,\ b=|B|\text{ are positive and even},\qquad
 c\le2b+4,\quad b\le2c-2,\quad \min(c,b)\le1000.
\]
There is no upper bound on any exponent and no adjacency hypothesis on these stationary supports.

This extends the [completed cap-64 seed census](https://github.com/tharunekam/math-work/blob/dafb9f0c44feee6fe99514d9b96a25af4a47d1f1/research/math-fleet/workers/w403/adjacent-moments/arbitrary-remote-supports/EvenStationarySeeds.md), which remains unchanged. This is an even/even seed census. Earlier all-height odd-cardinality censuses do not establish its input cases. The excluded difference \(c=b+2\) is instead the previously proved, parity-free canonical theorem of @YizhiJiao; the modulo-three exclusion is also prior work. The computations below begin only after these existing exclusions.

[OddMovingCounts.md](OddMovingCounts.md) proves that every nonconstant positive affine collision family has odd moving populations. In the registered odd/odd problem its stationary populations are therefore even. The direct and reciprocal comparisons give
\(c<2(b+3)\) and \(b+2<2(c+1)\), hence the displayed strip. The earlier empty-base theorem excludes both stationary sets being empty, while equality excludes exactly one being empty. Thus every such family has
\[
                         |C|,|B|\ge1002.
\]
Since both moving populations are positive, both full odd populations are at least 1003. Thus no such positive affine ray exists if either full population is at most 1001, independently of the other population.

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

The baseline has the factorial tail estimate \(4\cdot2^P/((J+1)!)^2\). The adaptive checks use the stronger geometric estimate below, which also controls the shifted derivative row. In either case a proved tail below one is covered by one outward unit. Raw moment rows are computed modulo the recorded binary precision; their omitted elementary-symmetric degrees have minimum exponent sum already larger than that precision.

The second program instead updates elementary-symmetric coefficients in descending order and computes normalized moments from their falling-factorial denominators. Its raw parity is independently reconstructed from the ordinary/rising factorial coefficients. Its larger error allowance covers every division and the final mantissa scaling. The programs also reconstruct selected primary prefixes as exact integers and rational numbers, rather than comparing only their branch counters.

For the elementary-coefficient reconstruction, let \(\delta_i\) be its nonnegative scaled coefficient error. Weighted by \(1/q^{\underline i}\), an insertion multiplies the old total error by at most \(1+2^{-e}\) and adds at most one: indeed \(\sum_{i=1}^q1/q^{\underline i}\le1\) for \(q\ge2\). Thus the weighted error is below \(3r\). The additional integer divisions cost at most the number of retained rows; scaling by a mantissa below two and taking its floor gives less than \(6r+2\,\text{rows}+1\). The implemented allowance \(8(r+1)+2\,\text{rows}+4\) also covers the omitted tail. The same argument applies to the active derivative weights \(1/q^{\underline{i+1}}\). No future derivative row is used after its side is full.

A depth or node-budget exit is always recorded as **open**. A completed theorem requires zero open prefixes, and no earlier truncated pass is described as complete.

## Two sharper all-height tail estimates

These estimates concern arbitrary distinct positive exponents and arbitrary permitted cardinalities; they are not finite-range heuristics.

### Exact reciprocal-mass extremum at a required exponent sum

Let \(x_1<\cdots<x_a\), \(a\ge1\), be unseen integer exponents with \(x_i\ge e+i-1\) and \(\sum x_i\ge S\). Put
\[
 D=\max\{0,S-ae-a(a-1)/2\}.
\]
Then
\[
 \sum_{i=1}^a2^{-x_i}
 \le 2^{1-e}(1-2^{-(a-1)})
       +2^{-(e+a-1+D)}.
\]
To prove this, write \(y_i=x_i-(e+i-1)\). The \(y_i\) are nonnegative and nondecreasing. If a non-last \(y_i\) is positive, decrease the first such \(y_i\) by one and increase \(y_a\) by one. Ordering remains valid, and the reciprocal sum increases by
\(2^{-x_i}-2^{-(x_a+1)}>0\).
Repeat, then decrease the last excess to \(D\). The displayed bound is attained by this final configuration. It is a mass bound; it does not assert that the actual last exponent reaches the final configuration's last exponent.

In the search, let the prefix sums be \(s,t\), the remaining counts be \(a,b\), and the fixed difference be \(\delta=\sum C-\sum B\). The ordinary future has required sum
\[
 S=\delta+t+be+b(b-1)/2-s.
\]
Consequently its excess above the consecutive minimum is
\[
 D_C=\max\{0,\delta+t-s+(b-a)e+
                       (b(b-1)-a(a-1))/2\}.
\]
The exceptional excess uses the negative of the expression inside this maximum. Empty future supports are handled separately. A rounded integer upper bound \(U\) on a geometric tail gives the safe finite-slot value \(U-\lfloor U/2^a\rfloor\); the isolated last term is rounded upward separately.

### The actual prefix derivative and a quadratic remainder

For a prefix \(P\) and future support \(F\), set
\[
 B_j(P)=\sum_i\frac{e_i(2^{-P})}{q^{\underline{i+j}}}.
\]
Every active \(j\le |F|\) satisfies \(|P|\le q-j\), so
\[
 B_j(P)=\frac{A_{q-j}(P)}{q^{\underline j}}
          \le\frac2{q^{\underline j}}.
\]
When \(q-j=1\), the prefix has at most one reciprocal weight and \(A_1<2\); when \(q-j=0\), it is empty and \(A_0=1\). Thus these endpoints cause no exception.

Writing \(u=\sum_F2^{-e}\le2^{1-e}\le1\), the exact expansion gives
\[
 A_q(P\cup F)=A_q(P)+B_1(P)u+\mathcal E,\qquad
 0\le\mathcal E
 \le 2\sum_{j\ge2}(u/q)^j
 \le \frac{4u^2}{q^2}.
\]
If only one future mark remains, \(\mathcal E=0\). The adaptive checks multiply an outward upper bound on the stored row \(B_1(P)\) by the sharp mass bound, then add the quadratic remainder. They retain the accumulated rounding allowance in that derivative row.

### Geometric truncation from distinctness

For every positive distinct exponent set,
\[
 e_j(2^{-U})\le
 2^{-j(j+1)/2}\prod_{i=1}^j(1-2^{-i})^{-1}
 <4\,2^{-j(j+1)/2}.
\]
The exact infinite-sum formula follows by writing an increasing tuple as its consecutive minimum plus nonnegative gaps. The product in the denominator is greater than \(1/4\): its first two factors give \(3/8\), and the remaining product is at least \(1-\sum_{i\ge3}2^{-i}=3/4\).

Even discarding every positive falling-factorial denominator, the missing scaled terms from degree \(m\) total less than
\[
                         16\,2^{P-m(m+1)/2},
\]
including the mantissa less than two. Row zero first omits degree \(J+1\); row one first omits prefix degree \(J\). Hence
\(J(J+1)/2>P+4\) makes both omitted tails smaller than one. The adaptive choices \(P=1536,J=56\) and \(P=2304,J=68\) satisfy this exactly. No support-height assumption enters this estimate.

## Actual completed receipt


The complete leading census contains **251,500** cardinality pairs in the strip.
The prior difference-two theorem removes **500**, and the modulo-three filter removes **83,833**.
The exact leading inequalities leave **872** oriented ((c,b,R,H)) inputs.

The first native pass at (P=768), depth 640 left six open inputs. Its 908 distinct sampled prefixes were reconstructed as exact integers and rational numbers (1,779 sample checks). That pass is preserved separately and is not described as complete. The completed adaptive certificate independently repeats every input in both arithmetic representations:

| Group | Inputs | Nodes per algorithm | Largest next exponent | Open prefixes |
|---|---:|---:|---:|---:|
| Other leading inputs |866|340,062|448|0|
| (c=630,b=326,R=1,H=2682) |1|107,855|671|0|
| (c=392,b=428,R=1,H=330) |1|61,401|811|0|
| (c=948,b=556,R=3,H=3721) |1|78,725|816|0|
| (c=1274,b=850,R=1,H=4239) |1|244,091|1,117|0|
| (c=768,b=964,R=4,H=1932) |1|684,381|1,621|0|
| (c=762,b=1122,R=1,H=3574) |1|466,101|1,567|0|
| **Total** |**872**|**1,982,616**|**1,621**|**0**|

Both algorithms produce the same complete 872-row receipt, including node counts and traversal checksums, and no completed prefix match.
The independent leading generator also reproduces the original 872 inputs exactly:
`4056903ad7e43e1639b4ddc832f4eca07854bd1270401517d5bbc8f4a1a5ff18`.
The complete row-list SHA-256 is
`a3a29973502dd1f54dbdd8543f4243f33fbdfb557154ba87a67b16614cb6d44a`.

The 866 baseline inputs use (P=768,J=40), depth 640, raw degree 36.
The next three use (P=1536,J=56), depth 1280, raw degree 50.
The last three use (P=2304,J=68), depth 2048, raw degree 64.
Every row records its actual precision. A three-million-node per-input limit is present but no final case reaches it.
The raw omitted-degree minimum sums are respectively 703,1326,2145, each above the corresponding modulus depth.
These are computation precisions, not bounds imposed on a hypothetical support.

A separate direct prefix audit passes **4,500** rational normalization enclosures, **4,468** derivative upper bounds and **90,000** exact raw-parity comparisons.
The tail fixture checks **65,535** finite reciprocal supports, **524,288** geometric inequalities, **12,610** Taylor remainder inequalities and **2,048** exact one-slot remainders, with zero failures.
The finite fixtures corroborate the general proofs above; those proofs justify the unrestricted height claim.

Reproduce the final certificate with standard Node.js, without packages:

```sh
node verify_even_seeds_1000.cjs 1000
node verify_even_seed_tail_bounds.cjs
```

Compare the outputs with [even-seeds-1000-check.json](even-seeds-1000-check.json) and [even-seed-tail-bounds-check.json](even-seed-tail-bounds-check.json).
The complete source is [verify_even_seeds_1000.cjs](verify_even_seeds_1000.cjs).
The earlier native pass and exact sample audit are preserved in [even-seeds-1000-native-checkpoint.json](even-seeds-1000-native-checkpoint.json); its compressed full record is ordinary zlib plus base64 and its unresolved counts are retained.

The complete BigInt replays ran in the ordinary V8 execution environment on 2026-12-07. Native C++ and Python were used for the earlier pass; when that executor became unavailable, no uncollected later process was treated as evidence. The first two adaptive closures also match already collected native results exactly.


The source and receipts preserve the complete leading input list or its deterministic generator, every final row, the rounding parameters, and the unresolved-prefix count. The final replay uses standard JavaScript BigInt with no packages; the archived native checkpoint uses Python's standard library and standard C++17. This is exact mathematical/computational evidence, not a new Lean kernel acceptance.

## Attribution and registered boundary

The original target and adjacent-support reduction retain @kamijyojapan's authorship. The parity-free count-difference-two theorem is @YizhiJiao's [canonical predecessor](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R2.lean), theorem \(\texttt{no_equal_prime_factor_count_collision}\). The modulo-three obstruction and normalized moment/prefix methods precede this census.

The new result is the explicit all-height even/even stationary-seed exclusion in the stated strip. It supplies a necessary condition for every registered positive affine ray. The original unrestricted H1, including isolated configurations and larger stationary bases, remains open.
