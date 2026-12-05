# Ordinary mixed rows of two distinct thin digit masks

The following example separates a complete cyclic mixed-row estimate from the ordinary estimate required at a physical boundary. Both inputs may have vanishing density while every complete mixed row is exactly its predicted size. Nevertheless, at one ordinary boundary the entire logarithmic main term is missing. The example concerns mixed rows only. It does not satisfy the simultaneous self-row estimates in the agent brief, and it does not rule out that brief's independently phased construction.

## Exact consecutive-moduli example

Take integers \(1\le k\le m/4\), and set \(q=m(m+1)\). The old digits comprise all \(x\bmod q\) with \(x\bmod m<k\). The new digits have \(y\bmod(m+1)<k\). Their densities are \(k/m\) and \(k/(m+1)\). For any target \(s\bmod q\) and pair \(0\le i,j<k\), the conditions \(x\equiv i\pmod m\), \(x\equiv s-j\pmod{m+1}\) select exactly one address per period by the Chinese remainder theorem. Thus every complete one-way mixed row has exactly \(k^2\) hits.

At target zero write \(x=i+mt\), \(0\le t\le m\). The second congruence becomes \(t\equiv i+j\pmod{m+1}\), and hence \(t=i+j\). All \(k^2\) addresses are of the form \(i+m(i+j)\), strictly less than \(q/2\). Consequently the second half of the period has zero hits, differing from the density-product prediction by \(k^2/2\). This is an ordinary crossing count: use the old interval \([q/2,q)\), new interval \([q,3q/2]\), and target \(2q\). Every old address has its complementary summand in the new interval. The harmless endpoint at \(q\) belongs only to the new interval. Taking \(k=\lfloor\sqrt{\log q}\rfloor\) gives discrepancy of order \(\log q\) at this target for all sufficiently large \(m\). The companion Lean file covers the carry parameter and first-half inequality.

## Fourier condition for every incomplete mixed row

Let \(D,E\subseteq\mathbb Z/q\), \(a=|D|\), \(b=|E|\), and use unnormalized Fourier transforms \(\widehat f(h)=\sum_x f(x)e^{-2\pi ihx/q}\). Let \(W_m\) be the indicator of \([0,m)\). For starts \(u\) and targets \(s\) define

\[
X(u,s;m)=\sum_x D(x)W_m(x-u)E(s-x).
\]

Its mean over \((u,s)\) is \(mab/q^2\). Its two-dimensional Fourier coefficient at \((h,j)\) is exactly

\[
\widehat X(h,j;m)=\widehat D(h+j)\,\widehat E(j)\,\widehat W_m(-h).
\]

This follows by making the independent substitutions \(v=x-u\) and \(y=s-x\). Thus any nonconstant coefficient gives an incomplete error lower bound equal to its absolute value divided by \(q^2\). If \(k\) is the positive circular distance of \(h\) to zero, one can choose \(m\) with \(|\widehat W_m(-h)|\ge q/(2\pi k)\). Indeed the order of \(h\) is at least two, so some \(|\sin(\pi mh/q)|\ge1/2\), while \(|\sin(\pi h/q)|\le\pi k/q\). For all \(\gamma\ne\beta\) this yields

\[
\frac{\max_{m,u,s}|X(u,s;m)-mab/q^2|}{ab/q}
\ \ge\ \frac{|\widehat D(\gamma)|}{a}\frac{|\widehat E(\beta)|}{b}
\frac{1}{2\pi\,\operatorname{dist}_q(\gamma,\beta)}.
\]

In particular, a family with relative error tending uniformly to zero must exclude old/new normalized Fourier coefficients which stay bounded below and lie a bounded distance apart. Disjoint Fourier supports by themselves only control complete cyclic rows. In the example above the complete-row supports have only the zero character in common, but the old and new masks have normalized coefficients approaching one at \(m+1\) and \(m\), respectively, when \(k=o(m)\).

For a criterion at any one cut length \(m\), the exact sum of squared sliding increments is

\[
\sum_{u,s}(X(u+1,s;m)-X(u,s;m))^2
=2\{ab-|D\cap(D-m)|\,|E\cap(E-m)|\}.
\]

Sliding the first interval by one removes \(D(u)E(s-u)\) and adds \(D(u+m)E(s-u-m)\). Expand the square and sum independently over \(u\) and \(s-u\). Therefore constant incomplete counts over all starts and targets at length \(m\), for two nonempty inputs, require \(m\) to be an actual period of both masks. This applies even if the complete rows are exactly flat.

## Deterministic balancing of the mixed rows

The crossing estimate alone *can* be repaired. Freeze any \(k\) old residues \(D\bmod m\). For the new mask modulo \(m+1\) use the mechanical word with value \(\lfloor (t+1)k/(m+1)\rfloor-\lfloor tk/(m+1)\rfloor\) at residue \(t\). Its count on every consecutive integer interval of length \(h\) differs from \(hk/(m+1)\) by less than one, by telescoping. For an ordinary target \(s\) and an old interval of length \(B\), write the first summand as \(i+mt\) for each \(i\in D\). The allowed \(t\)'s are consecutive and their number differs from \(B/m\) by less than one. The new digit \(s-i-mt\bmod(m+1)\) runs in consecutive order. Therefore every mixed row, for every start and length, satisfies

\[
\left|X-\frac{B k^2}{m(m+1)}\right| < k\left(1+\frac{k}{m+1}\right).
\]

The argument also permits a different phase of a balanced word on every residue class of the new integer modulo \(m\). More generally, write the new integer as \(j+mt'\) and place a balanced word of slope \(k/P\) and an arbitrary initial phase on \(t'\) for each \(j\). For fixed \(i\), the new class \(j\) is fixed and \(t'\) traverses consecutive integers in descending order. The uniform error is less than \(k(1+k/P)\) about \(Bk^2/(mP)\). Arbitrary interval restrictions on both summands reduce to a single interval by intersection. When \(B\) has order \(mP\) and \(k^2\) has order \(\log(mP)\), this gives a deterministic \(o(\log(mP))\) additive error on all mixed rows.

## Quantitative cost of changing the old self rows

Let \(H=m(m+1)\), let \(B\) be the old \(k\)-residue mask in \([0,H)\), and suppose \(Y\subset[0,H)\) has every ordinary self-row count at most \(Kk^2\). For \(T=Y\cap B\) the \(|T|^2\) ordered pairs have sums in at most \(k(k+1)/2\) residue classes modulo \(m\). Each class has at most \(2H/m+1\) possible integer targets in \([0,2H)\). It follows that

\[
|T|^2\le K k^2(2H/m+1)k(k+1)/2.
\]

Since \(|B|=k(m+1)\), the fraction of the old mask retained is at most \(O_K(k/\sqrt m)\). Thus preserving all but a vanishing fraction of the periodic mask cannot restore a self-row upper bound of logarithmic size at \(k\asymp\sqrt{\log H}\). The argument permits arbitrary modifications elsewhere in the set.

## Quadratic phases on balanced fibers

Take an odd prime \(p\), \(1\le k<p/2\), and build the new digit table in a window of length \(p^2\), writing an address as \(x+pt\) for representatives \(x,t\in[0,p)\). At each low digit \(x\) let its allowed high residues be \(f(x)+d\{0,\ldots,k-1\}\subset\mathbb F_p\), where \(d=k^{-1}\pmod p\) and \(f(x)=ax^2+bx+c\) with \(a\ne0\) in \(\mathbb F_p\). All such fibers are translates of the mechanical word above: its ones are exactly the \(t\) with \(kt\bmod p\in[p-k,p)\). Hence the preceding mixed estimate holds against the fixed old residue mask irrespective of \(a,b,c\).

Now fix low target \(s=p-1\). Every pair of low residues with sum \(s\bmod p\) has ordinary integer sum exactly \(p-1\). For an ordered pair of fiber offsets \(d i,d j\), its number of representations at high target \(u\bmod p\) is

\[
1+\chi((u-C_{i+j})/(2a)),\qquad C_v=as^2/2+bs+2c+dv,
\]

by completing the square in \(f(x)+f(s-x)=2a(x-s/2)^2+as^2/2+bs+2c\). Here \(\chi\) is the quadratic character with \(\chi(0)=0\). There are \(L=2k-1\) distinct shifts \(C_v\). At least

\[
p/2^L-L\sqrt p-L
\]

choices of \(u\) make every indicated character equal to \(+1\). To see the bound, expand \(2^{-L}\sum_u\prod_v(1+\chi((u-C_v)/(2a)))\). The term for the empty product is \(p/2^L\). Each nonempty subset of shifts yields the character of a scalar times a square-free product of distinct linear factors, with character sum bounded by \((L-1)\sqrt p\) by Weil's bound. At most \(L\) exceptional roots must be discarded. A sufficient regime is \(k=o(\log p)\), in particular \(k\asymp\sqrt{\log(p^2)}\). [Weil's character sum estimate, Theorem 4.3](https://people.cs.uchicago.edu/~laci/HANDOUTS/weil.pdf)

For that \(u\), the cyclic high self-row contains exactly \(2k^2\) ordered pairs. Since the low digit does not carry, it equals the sum of the two ordinary row counts at \(s+pu\) and \(s+p(u+p)\). The triangular density-product predictions for these two rows sum to exactly \(k^2\): their unconstrained ordered pair counts in the full window add to \(p^2\), and the squared density is \((k/p)^2\). At least one ordinary self-row therefore differs from its prediction by \(k^2/2\) or more. This excludes this particular quadratic choice of phases. General fiber phases and old sets with independently varying fibers require new estimates.

## Retaining the new self estimate while balancing the crossing

The following transfer uses a prime-plane input as in the Dec. 4 07:53 agent brief. It is conditional on those finite-plane estimates. Let \(T\subset(\mathbb Z/p)^2\) have every cyclic self row \((1+o(1))h^2\), uniformly. Assume each low-coordinate fiber outside a bounded number of exceptions has \(h+o(h)\) points, and each exception has \(O(h)\) points. The brief describes these fiber counts for the height coordinate of its old signed parabola table, so use that coordinate as the low digit. Assume \(h\to\infty\).

Make a periodic new integer mask of period \(P=tp^2\) out of the addresses \(x+pc+tp y\) with \((x,y)\in T\), \(0\le c<t\), using representatives in \([0,p)\). For a target with low digit \(s\), middle digit \(b\), and high digit \(w\), the low pair contributes a carry \(\kappa\in\{0,1\}\). Of the \(t\) middle pairs with sum congruent to \(b-\kappa\), exactly \(b+1-\kappa\) produce zero high carry, and \(t-b-1+\kappa\) produce high carry one. This includes \(b=0,\kappa=1\). Replacing \(\kappa\) by zero in the two coefficients changes the total by at most the sum of the *complete* plane self counts at \((s,w)\) and \((s,w-1)\), which is \(O(h^2)\). The resulting expression is a weighted sum of those two complete counts, of total weight \(t\). Hence each complete cyclic integer self row has \((1+o(1)+O(1/t))th^2\) hits. For a physical target with a first-summand overlap of \(B\le H\) consecutive addresses, the endpoints of the period decomposition cost \(O(th^2)\) by nonnegativity.

For the mixed term, use any frozen set of \(h\) low residues modulo \(p\) for the old side. At a target \(s\), the complete length-\(P\) count is \(t\sum_{i\in D}|T_{s-i}|=(1+o(1))th^2\), uniformly, since \(s-i\) encounters each exceptional fiber at most once. A residual incomplete interval costs at most a whole complete count, hence \(O(th^2)\). In both cases the ordinary estimate is

\[
X=B(h/p)^2+o(H h^2/p^2)+O(th^2).
\]

Taking \(Hh^2/p^2\asymp\log H\), \(t\to\infty\), and \(t=o(H/p^2)\) turns both additive errors into \(o(\log H)\). These parameter relations are compatible, for example \(h=(\log p)^{1/10}+O(1)\), \(H\asymp p^2\log p/h^2\), and \(t\asymp (\log p)^{1/4}\). The periodic old mask still has empty self-sum classes. Thus this transfer meets the new self-row and all ordinary mixed-row tests against the specified old input. It leaves open an extension against a frozen input that already satisfies its own self-row condition.
