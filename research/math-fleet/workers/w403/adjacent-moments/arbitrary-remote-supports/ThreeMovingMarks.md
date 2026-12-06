# A collision profile cannot move just three exceptional marks

In the adjacent-moment problem of [the registered parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean), all actual marks have positive integer exponents. Use the two moments of that reduction, in the notation of [SparseRemoteSupports.md](SparseRemoteSupports.md). If \(A\) is a fixed group of marks, \(W_d(A)=\sum_{I\subset A}(d)_{|I|}\prod_{a\in I}2^a\), with rising factorial \((d)_j\). Adding moving marks \(2^{a_i}t^{s_i}\) gives the Laurent polynomial
\[
 \sum_I (d)_{|I|}W_{d+|I|}(A)\,2^{\sum_{i\in I}a_i}t^{\sum_{i\in I}s_i}.
\]
Actual exponents on each side, including those in its fixed set, are distinct at \(t=1\). All the displayed coefficients are positive integers.

**Theorem.** If the ordinary polynomial with \(d=1\) equals the exceptional polynomial with \(d=3\), the exceptional side cannot have exactly one, two or three moving marks of nonzero integral slope. This allows arbitrary fixed supports \(C,B\), respectively, and arbitrary finite moving ordinary support. More generally, for any number of moving marks, a mixed-sign identity is impossible whenever there is exactly one exceptional mark of either sign. This result concerns identities along affine families. It leaves isolated integer equalities open.

### One sign with a unique exceptional mark

Reverse slopes if necessary so there is one negative exceptional mark, of offset \(2^z\), and at least one positive one. Every negative Laurent coefficient contains the negative mark. The coefficient at the bottom degree equals \(3W_4(B)2^z\), so the gcd of the negative coefficients has 2-adic valuation \(z\). On the ordinary side let \(a\) be the smallest actual exponent among its \(k\) negative marks. At its own negative degree the singleton has valuation \(a\), and every other contributing term has strictly higher valuation. Indeed any other singleton at this degree has a larger actual exponent, and any product of at least two marks includes a negative mark and at least one more positive **actual exponent**, irrespective of the signs of the slopes. All \(W_j(C)\) are odd. Thus the corresponding ordinary gcd has valuation \(a\). At the bottom degree the ordinary valuation also equals the valuation of the exceptional bottom coefficient, giving
\[
 a=z=\nu_2(k!)+\sum_{s_i<0}a_i.
\]
Positivity of all \(a_i\) forces \(k=1\). The two bottom coefficients then give \(W_2(C)=3W_4(B)\). For actual even weights both \(W_2(C)\) and \(W_4(B)\) are \(1\bmod4\). This contradiction handles all genuinely mixed directions on up to three exceptional marks.

### Three positive slopes

Reverse the parameter if all moving exceptional slopes are negative. A negative ordinary slope would produce a negative degree, so all moving ordinary slopes are positive as well. The case of one or two positive slopes was proved in [TwoCoordinateObstruction.md](TwoCoordinateObstruction.md); that proof allows arbitrary distinct offsets for ones sharing a slope. Here let three exceptional slopes be positive, with arbitrary positive dyadic offsets, and let \(m\) be the number of moving ordinary marks. Equal constant terms give \(W_1(C)=W_3(B)\). For any \(A\), \(W_d(A)\) depends only on \(d\bmod3\) modulo three, and \(W_3(A)\equiv1\bmod3\). Write \(o(n)=n/2^{\nu_2(n)}\). Equality of top degrees and their coefficients, followed by cancelling powers of two, gives
\[
 o(m!)W_{m+1}(C)=15W_6(B).
\]
If \(m\ge6\), this contradicts divisibility by nine. If \(m\le1\), there are too few degrees because three positive marks have at least four distinct subset sums. At \(m=2\) the left is \(W_3(C)\equiv1\bmod3\). At \(m=3\) cancellation gives \(W_4(C)=5W_6(B)\), whereas \(W_4(C)\equiv W_1(C)=W_3(B)\equiv1\bmod3\). At \(m=4\) it gives \(u=W_2(C)\equiv W_5(C)\equiv2\bmod3\).

To rule out \(m=4\) and constrain \(m=5\), put \(\epsilon_i=2^{a_i}\bmod3\), \(P(t)=\sum\epsilon_i t^{s_i}\), and \(D(t)=\sum t^{2s_i}\). All nonconstant exceptional terms vanish modulo three. On the ordinary side only singleton and two-mark terms contribute, and \(W_3(C)\equiv1\bmod3\). Cancelling constants leaves
\[
 P(t)^2+uP(t)=D(t)\qquad\text{in }\mathbf F_3[t].
\]
For \(m=4\), evaluation at 1 would give \(z^2+2z-4=0\), which has no root. Consequently \(m=5\). At 1 the quadratic has a root only if \(u\ne0\); its discriminant is then \(u^2+4\cdot5=0\) in \(\mathbf F_3\). Thus \(2P(1)+u=0\). Differentiating at 1 yields \(\sum s_i\equiv0\bmod3\). The same conclusion applies after dividing all slopes by a common positive integer when the resulting slopes are integral.

By positivity the ordinary and exceptional subset-sum degree sets coincide. Let \(p\) be their smallest positive member. Every ordinary slope is at least \(p\). If all three exceptional slopes equal \(p\), their total \(3p\) is too small for five ordinary marks. If exactly two equal \(p\), write the last as \(r\). The total gives \(r\ge3p\). At \(r=3p\) all five ordinary slopes equal \(p\), contradicting the derivative condition after division by \(p\). At \(r>3p\) there is no degree \(3p\), so there are at most two ordinary \(p\)'s and no ordinary \(2p\) (there is at least one \(p\)). Achieving \(2p\) forces exactly two \(p\)'s. The other three ordinary marks have slopes at least \(r\), exceeding the available total \(2p+r\).

If the exceptional minimum occurs once, one ordinary \(p\) is impossible: the smallest-degree coefficient would give \(W_2(C)=3W_4(B)\) by comparing the dyadic offsets. There are therefore at least two ordinary \(p\)'s, so \(2p\) is present in the exceptional subset sums. With a unique minimum this forces a single exceptional mark of slope \(2p\). Write the three slopes \(p,2p,r\); the total bound gives \(r\ge2p\). At \(r=2p\) the five ordinary slopes all equal \(p\), again impossible by differentiation. If \(r>2p\) and \(r\notin\{3p,4p\}\), no degree \(4p\) is available. The at least two \(p\)'s exclude ordinary slopes \(2p\) and \(3p\), and there are at most three ordinary \(p\)'s. All other ordinary slopes are at least \(r\). The five slopes then total at least \(\min(3p+2r,2p+3r)>3p+r\). At \(r=4p\) all degrees are multiples of \(p\), and the total \(7p\) contradicts the derivative condition.

The last triple is \(p,2p,3p\). The five ordinary slopes are \(p,p,p,p,2p\). Write \(a_1<a_2<a_3<a_4\) for the actual exponents of the four ordinary \(p\)-marks, \(y\) for the \(2p\)-mark, and \(x,z,w\) for the exceptional exponents in slope order. The valuations of the coefficients at \(p,5p,6p\) are, respectively,
\[
 (a_1,\;3+y+a_1+a_2+a_3,\;3+y+\textstyle\sum a_i)
 \quad\text{and}\quad
 (x,\;2+z+w,\;2+x+z+w).
\]
For example the ordinary \(5p\) coefficient is \(24W_5(C)2^y e_3(2^{a_1},\ldots,2^{a_4})\): the term omitting \(a_4\) has the unique lowest valuation. Comparing the first coefficients gives \(x=a_1\), while subtracting the last two gives \(x=a_4\). This is impossible.

### Counting actual exceptional supports

In each bounded-ratio cluster use the finite affine profiles of [the preceding paper](TwoCoordinateObstruction.md), constructed at an actual solution. Their rational kernel gives Laurent polynomial identities after clearing denominators, with offsets taken at that solution; this preserves positive actual exponents and distinctness. Any three independent high **singleton** parameters therefore force codimension at least three. Any two whose parameters represent a singleton and an adjacent pair force codimension at least two. These are statements about the entire profile space including other high parameters: codimension less than \(k\) would give a nonzero rational direction supported on any specified \(k\) coordinates. In particular, in a box \(H\le e_i\le K H\) with \(K\) fixed, an \(n\)-element exceptional support having a designated adjacent pair and \(n\ge5\) admits at most \(O_{n,K}(H^{n-4})\) candidate tuples for any finite ordinary support. After choosing the pair there are \(n-1\) coordinates and \(n-2\ge3\) independent singleton coordinates.

Across **all** scales, for fixed odd \(n\ge5\), the number \(E_n(X)\) of adjacent \(n\)-element supports through \(X\) which can match any ordinary support satisfies
\[
 E_n(X)\ll_n\left(\frac{X}{\log\log X}\right)^{n-2}.
\]
For the proof choose a designated pair, put \(d=n-1\), and use dyadic shells \(Y\le\max e_i<2Y\). Let \(\delta=C_n/\log\log X\), with \(C_n\) sufficiently large as below. If the second-largest coordinate is \(<\delta Y\), fix the other \(d-1\) coordinates in \(O_n((1+\delta Y)^{d-1})\) ways. The fixed-ratio top cluster consists of one parameter when \(\delta\) is sufficiently small, and permits \(O_n(1)\) top choices by the first paper's valuation-merger bound and one-parameter obstruction. Summing shells gives \(O_n((\delta X)^{d-1}+\log X)\).

Otherwise start a top cluster with the largest two coordinates. Include successively smaller coordinates while the next is within a factor \(16(n+1)\) of the smallest included one. At the resulting minimum scale \(H\), all lower weights together have log-moment less than \(H\) for sufficiently large \(H\), and the ratio from largest to smallest in the cluster is \(O_n(1/\delta)\). The comparable-case construction thus uses \(m=O_n(1/\delta)\) high ordinary marks. The number of merger profiles is bounded by \(\exp(O(N\log N))\), \(N=2^m+2^n\), uniformly over the fixed lower tuple. Taking \(C_n\) large gives \(N\log N=o(\log X)\). Every profile has codimension at least two since the chosen two coordinates are either singletons or a singleton and the pair. To make \(H\) uniform for all tuples considered, group the smallest top coordinate by its dyadic interval and use its lower endpoint as the cutoff; shrinkage by a factor at most two preserves the low-moment bound. The low ordinary prefix is then uniquely determined by the lower exceptional tuple and that cutoff. Each shell therefore contributes at most \(X^{o(1)}(1+Y)^{d-2}\), including all lower tuples and the dyadic choice of \(H\). The same estimates for bounded \(H\) follow by counting all coordinates \(O_n(1/\delta)\) directly. Summing proves the result. The earlier \(O(\sqrt X)\) for adjacent triples remains stronger at \(n=3\).

The verifier independently expands coefficients, enumerates integer degree supports in a bounded test, and checks the final valuation conflict. The proof above covers unbounded slopes, offsets and fixed supports. It gives neither a complete proof of the registered leaf nor a new filing. The prior registered formulation is due to @kamijyojapan, using the @RoaringRagnar representation. The earlier finite triple exclusions by @YizhiJiao and @jknollm concern different bounds. [Verifier](verify-three-moving.cjs) · [Replay](three-moving-check.json)
