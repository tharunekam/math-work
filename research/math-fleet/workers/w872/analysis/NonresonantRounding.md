# Integer triple sums after rounding a Bose–Chowla set

Let \(A_q\) be the \(q\) canonical integer representatives in \([0,M-1]\) of the cubic Bose–Chowla set, where \(M=q^3-1\) and \(q\) tends to infinity through prime powers. For any offsets \(\beta_q\) put \(F_q(a)=\lfloor s_q a+\beta_q\rfloor\). Suppose \(s_q\to s\), \(0<s\le1\), and for each fixed integer \(k\ne0\),
\[
                         M\|ks_q\|_{\mathbb R/\mathbb Z}\to\infty.                \tag{1}
\]
For any \(U_q\subseteq A_q\) such that \(F_q(U_q)\) has unique three-term multiset sums in the integers,
\[
                     \limsup_q |F_q(U_q)|^3/(s_qM)\le1/3.                         \tag{2}
\]
In an output interval of length \(N_q\) with \(N_q/(s_qM)\to w\in(0,1]\), the upper bound on the cubed cardinality in that interval divided by \(N_q\) is \(w^2/3\). This applies at every fixed irrational slope in \((0,1)\). It also applies when \(s_q\uparrow1\) with \(M(1-s_q)\to\infty\), even though the lost fraction of the interval tends to zero. Exact slope one falls outside (1). The result concerns the rounded Bose construction and arbitrary thinnings of it.

## The splitting estimate

Write \(a=\log_g(\theta-x)\), where \(x\in\mathbb F_q\), \(g\) generates \(\mathbb F_{q^3}^{\times}\), and \(\theta\) has degree three. We use the finite-field estimates in W34's [odd-characteristic splitting argument](../../w34/runs/20261204-erdos241/RESEARCH_BOSE_ALL_FIXED_QUOTIENTS.md) and [characteristic-two companion](../../w34/runs/20261204-erdos241/RESEARCH_BOSE_SIMULTANEOUS_CHAR_TWO.md).

For a fixed finite set \(J\subset\mathbb Z\), choose an ordered splitting in \(\mathbb F_q\) of each monic cubic \(f_j\) with \(f_j(\theta)=g^{j-j_0}f_{j_0}(\theta)\). An anchor row \(j_0\) supplies the monic input cubic. Count simultaneous ordered splittings with weight \(q^{-3}\) per record. The three anchor labels can carry separate arbitrary weights bounded by one. Two positions in every other row may each carry a multiplicative character evaluated at that position's \(\theta-x\). With all free characters principal the main term is the product of the three empirical anchor means. With any nonprincipal free character it is zero. The error is \(O_{|J|}(q^{-1/4})\), uniformly in the characters, multipliers and weights. For a single row this is independent sampling.

To use the cited proofs here, take their distinct multiplier list to be \(g^{j-j_0}\), including 1. The doubled pencil has factors indexed by the nonidentity entries and two independent copies of the second pencil parameter. The private branch and independent permutation calculations use distinct multipliers and treat proportional entries explicitly. The curve character estimate uses the number of factors and is uniform in character orders. These steps do not require subgroup closure. Reanchoring replaces the list by ratios to the new anchor and gives the same ensemble. The subgroup used in W34's application forces identical projected sums, whereas the ordinary logarithms here give prescribed cyclic differences \(j-j_0\).

## The joint law of height and fractional part

Assign to a label the pair \(u=a/M\), \(t=\{s_q a+\beta_q\}\). On the full integer grid the pairs converge to uniform area measure on the unit square. Mode \((l,k)\) has frequency \(l/M+k s_q\) times a constant phase. Its geometric mean tends to zero by (1) for \(k\ne0\). With \(k=0\) and fixed \(l\ne0\) it vanishes for large \(M\).

The same convergence holds for the marks. An exponential of any real frequency restricted to the \(M\)-grid has normalized cyclic Fourier coefficients of total absolute value \(O(\log(2M))\). The two nearest grid frequencies cost \(O(1)\), and those at distance of order \(i/M\) cost \(O(1/i)\) by the geometric sum. Completing against the bound \(2\sqrt q\) on each nonprincipal coefficient of \(1_{A_q}\) gives an error \(O(q^{-1/2}\log(2M))\) in each empirical mean. [Katz, Theorem 1](https://web.math.princeton.edu/~nmk/old/estcharsums.pdf)

The three anchor slots and two free slots per response row have jointly independent uniform pairs in the limit. For a fixed joint Fourier monomial, expand each free exponential on the cyclic grid. The total splitting error is \(O_J(q^{-1/4}\log^{2(|J|-1)}(2M))=o(1)\), and only principal characters supply a main term. Trigonometric approximation yields weak convergence. On a subsequence the kept empirical measure tends to \(p(u,t)\,du\,dt\), \(0\le p\le1\), by domination. Requiring any anchor slots to be kept gives this same limiting measure in each such slot and uniform area in each unmarked slot, by using bounded input weights. Affine cuts and box faces below have limiting measure zero in the free coordinates.

## Packing equal rounded sums

For \(u\in(0,1)\) and \(v\in(0,s)\), put
\[
               t_j=(v+js)/3,\qquad J=\{j\in\mathbb Z:0<t_j<1\}.
\]
Ignore the finitely many \(v\) with some \(v+js=0,3\). For almost every \((u,v)\), each \((u,t_j)\) is a Lebesgue point of \(p\), since these changes of variables have nonzero Jacobian. In every slot of row \(j\) impose a physical interval of width \(b\) about \(u\) and a phase interval of width \(b\) about \(t_j\). Take \(b>0\) small compared with \(1/6\) and all distances to the square boundary.

The old triple sums of rows \(j,j_0\) differ by \(j-j_0\) modulo \(M\). The common physical interval makes this their exact integer difference for large \(q\). The difference of their rounded triple sums is then an integer within \(3b+|(s_q-s)(j-j_0)|\) of zero. Thus all rounded sums coincide. We may remove \(O_s(1)\) old marks to make the rounding map injective. Equal images imply an old positive difference at most \(2/s\) for large \(q\), and \(B_2\) allows each positive difference only once. This leaves the limiting densities intact. Distinct rows give distinct rounded multisets since their old sums differ. Consequently at most one row can be completely kept.

On this event, relative to the anchor, each forced physical coordinate is the sum of the anchor heights less the two free response heights plus \((j-j_0)/M\). First restrict to this unwrapped physical box. The remaining phase modulo one equals the anchor phase sum less the two free response phases plus \(s_q(j-j_0)\). The local real branch through \(t_j\) is selected for small \(b\) because \(3t_j-3t_{j_0}=s(j-j_0)\). All moving faces converge to affine hyperplanes of limiting measure zero.

Writing \(d=|J|\), the unmarked mass after \(q\to\infty\) is \(c_J b^{2(2d+1)}\) with \(c_J>0\). Center and scale the \(2d+1\) free pairs. A fixed cube with linear restrictions results, and an open neighborhood of all zero displacements is admissible. This unmarked event is identical whichever row is designated anchor. The event with a fully kept anchor has this mass times \(p(u,t_{j_0})^3+o(1)\) as \(b\downarrow0\). In each of the three telescoping terms the integral of the one density error on the local two-dimensional box is \(o(b^2)\), while the other free-coordinate volumes contribute at most \(b^{4d}\).

Sum these marked masses over the rows and bound by the unmarked mass. After division and \(b\downarrow0\) one obtains
\[
                    \sum_{j\in J}p(u,(v+js)/3)^3\le1 .
\]
Integrating \(v\) over \((0,s)\) tiles the interval \((0,3)\) with \(v+js\), up to endpoints. Thus \(3\int_0^1p(u,t)^3dt\le s\) almost everywhere in \(u\). Jensen gives \(\int_0^1p(u,t)dt\le(s/3)^{1/3}\). A physical interval of limiting width \(w\) therefore contains at most \((s/3)^{1/3}wq+o(q)\) kept labels in the limsup sense. Output intervals pull back to physical intervals of at most the corresponding limiting width, with vanishing endpoint errors. This proves (2) and its window version since \(q^3/M\to1\).

## A count that can be checked on finite examples

Let \(D_q\) count pairs of disjoint three-element subsets with old integer sums \(T,T+1\), six distinct rounded images and equal rounded sums in the full construction. Write \(H\) for the distribution function of a sum of five independent \([0,1]\)-uniform variables. Under (1),
\[
 \lim_q 36D_q/q^3=\frac{11}{20}\big[H(3-s)-H(2-s)\big].
\]
Use two rows with offsets 0 and 1. In the five free heights, the ordinary difference is \(+1\) precisely when the unwrapped forced height belongs to \([0,1)\). Its limiting probability is \(H(3)-H(2)=11/20\), by reflecting the two subtracted uniforms. On this event the rounded difference is the floor of \(s_q+t_1+t_2+t_3-t_4-t_5\); the missing phase is its fractional part. The free phases are independent of the physical event. Coincident old labels or rounded images imply that two physical heights approach equality, a null affine cut, also for the forced sixth height. Every simple oriented pair accounts for \(3!^2=36\) orderings. Inclusion–exclusion gives \(H(x)=\sum_{j=0}^5(-1)^j\binom5j(x-j)_+^5/120\); at \(s=1\) the resulting ordered coefficient is \(143/1200\).

For \(s_q=(q-1)/q,\ \beta_q=0\), direct enumeration gives \(D_q=0,2,11,63,217,569,2791\) at \(q=7,11,19,31,43,61,97\), respectively. The verifier constructs the finite field, checks all cyclic triple sums including repetitions, and counts pairs of distinct old sums exactly one apart. [Finite verifier](../turnpike/verify_nonresonant_rounding.js)
