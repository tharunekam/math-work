# Seventeen moment tests characterize a saturated chord

Let \(X\) consist of 37 points in the complex plane with no three collinear and no four concyclic. Fix a chord \(ab\). Write \(Q=\{q(x):x\in X\setminus\{a,b\}\}\), where \(q(x)\) is the phase of twice the oriented angle from \(b-x\) to \(a-x\). Thus \(q(x)=w_{ax}/w_{bx}\), with \(w_{ax}=(a-x)/\overline{(a-x)}\). The 35 elements of \(Q\) are distinct unit complex numbers and none equals 1. Two different completing points make triangles of the same circumradius exactly when their phases are reciprocal. The companion saturated-chord lemma also gives

\[
\zeta:=\prod_{q\in Q}q=u_a/u_b,\qquad
u_a=p'(a)/\overline{p'(a)},\qquad p(z)=\prod_{v\in X}(z-v).
\]

**Theorem.** The chord has 17 doubleton radius classes and one singleton if and only if

\[
 \operatorname{Im}\left(\sum_{q\in Q}q^j-\zeta^j\right)=0
 \quad\text{for every }1\le j\le17.
\]

**Proof.** At a saturated chord the 17 reciprocal pairs each contribute real power sums and the singleton contributes \(\zeta^j\).

Conversely, adjoin \(\zeta^{-1}\) to \(Q\), retaining multiplicities, and call the resulting 36-element multiset \(L\). Its product is 1. Each power sum of \(L\) up to order 17 is real by the assumed tests and \(\operatorname{Im}(\zeta^{-j})=-\operatorname{Im}(\zeta^j)\). Newton's identities successively imply that the elementary symmetric coefficients \(e_1,\ldots,e_{17}\) are real. For unit elements with product 1, complementation of subsets gives \(e_{36-k}=\overline{e_k}\). In particular \(e_{18}\) is real automatically. Every coefficient of the monic polynomial with roots \(L\) is real. Its roots are therefore closed, with multiplicity, under complex conjugation.

If \(\zeta\) is nonreal, the added \(\zeta^{-1}\) forces \(\zeta\) to occur in \(Q\). Removing these conjugates leaves 34 distinct, conjugation-invariant roots from \(Q\). They contain no \(+1\), and if they contained \(-1\) there would be exactly one real root, which is impossible by parity. Thus they form 17 distinct reciprocal pairs.

If \(\zeta=-1\), removing the added real root shows \(Q\) is itself conjugation-invariant. Its odd cardinality, distinct elements and absence of \(+1\) force one \(-1\) root and 17 reciprocal pairs. If \(\zeta=1\), the same argument forces one \(-1\) root and 17 reciprocal pairs in \(Q\), contradicting \(\prod Q=1\). These cases exhaust the possibilities. \(\square\)

The previous exact rational, general-position example with a predicted but unsaturated chord shows that the first moment already adds information. At its marked chord 15 genuine reciprocal pairs contribute zero imaginary part, and the predicted singleton contributes \(\zeta=-1\). Four unpaired directions remain, represented by \(1+i,1+2i,2+3i,-11-3i\). Their unit phases \(v/\bar v\) have product 1 but their imaginary parts sum to \(42/13\). Hence the derivative singleton prediction can hold even when the first new test fails.

## A common rank constraint on nearly all chords

Set \(w_{aa}=0\), and for \(j\ge1\) define

\[
 S^{(j)}_{ab}=\operatorname{Im}\sum_{x\in X} w_{ax}^j\overline{w_{bx}^j}.
\]

This real skew array is computed from pair directions. On every saturated chord it equals
\(\operatorname{Im}(u_a^j\overline{u_b^j})\). The latter array is the difference of two real outer products of the real and imaginary parts of \(u^j\), so it has rank at most two. In particular, whenever all six chords of \(\{a,b,c,d\}\) are saturated,

\[
 S^{(j)}_{ab}S^{(j)}_{cd}-S^{(j)}_{ac}S^{(j)}_{bd}
       +S^{(j)}_{ad}S^{(j)}_{bc}=0 .
\]

This follows for every \(j\ge1\). The tests up to \(j=17\) suffice to characterize the individual chords. The displayed four-point identities eliminate the derivative phases \(u\) and are necessary consequences on the specified subsets.

Under the no-rainbow assumptions at the retained endpoint \(K=58\), the ordered deficit bound \(\delta\le46\) allows at most 23 unsaturated chords. The same collection of at least \(\binom{37}{4}-23\binom{35}{2}=52{,}360\) four-sets therefore satisfies the identity for every \(j\). This follows by counting the four-sets containing a specified unsaturated chord. There also exists one common set of at least 17 vertices on which every chord is saturated. In the graph of unsaturated chords, a uniformly random vertex ordering selects an independent set by taking vertices preceding all of their neighbors. Its expected size is \(\sum_v1/(1+d_v)\ge37^2/(37+2\cdot23)>16\), by Cauchy–Schwarz. Some ordering thus selects 17 vertices. Every restricted array \(S^{(j)}\) on this same set has rank at most two.

These are genuine geometric constraints on a configuration at the endpoint. The scalar model has no pair directions at all, so it cannot certify their compatibility or a contradiction. This argument supplies no upper bound of 642 for the number of predicted or saturated chords and gives no proof of the registered \(P.H3\) leaf.
