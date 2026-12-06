# Finite positive affine tangents for the totient distribution

Let \(\mu\) be the law of \(X=\prod_p(1-1/p)^{B_p}\), where the bits are independent with \(\Pr(B_p=1)=1/p\), and let \(F\) be its distribution function. For \(h>0\) an affine tangent of slope \(L\) at \(z\) means here that along a sequence \(h_j\downarrow0\),
\[
        {F(z+h_j u)-F(z)\over h_j}\longrightarrow L u
                  \quad\hbox{uniformly on compact sets of real }u.         \tag{1}
\]
The normalization is the length \(h_j\), with no further normalization by local mass.

**Theorem.** For each compact interval \(J\subset(0,1)\) with nonempty interior there is \(c_J>0\) and a dense \(G_\delta\) subset of \(\operatorname{int}J\) on which, for every \(d>0\), (1) holds for some \(L\in[c_Jd,2d]\). In particular the slopes attained along subsequences at each of these fixed centres are positive at arbitrarily small and arbitrarily large magnitudes. This does not give a finite positive derivative, which would require convergence through all scales to the same slope.

We use the classical continuity, singularity, and Euler-product description of the totient distribution. For the historical results on continuity and singularity see V. Toulmonde, *Module de continuité de la fonction de répartition de \(\varphi(n)/n\)*, Acta Arith. 121 (2006), 367–402, §1, [publisher](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/121/44/83896/module-de-continuite-de-la-fonction-de-repartition-de-varphi-n-n). Throughout, \(D^-\) denotes the upper left density at \(x\), namely \(\limsup_{h\downarrow0}\mu([x-h,x])/h\).

## A one-sided bound on weighted coarse shells

Write \(A(s)=\mu((x,x+s])\), for \(x\in J\), and fix \(s_0>0\) small compared with the distances of \(J\) from 0 and 1. We first prove that \(D^-<\infty\) implies
\[
 \limsup_{R\to\infty}{1\over\log R}\int_{1/R}^{s_0}{dA(s)\over s}
 +\limsup_{R\to\infty}{1\over\log R}\int_{1/R}^{s_0}{A(s)\over s^2}\,ds
 \ \ll_J D^-.                                                              \tag{2}
\]

The insertion estimate used twice below is as follows. Put \(h=1/H\), take \(b\in[.90,.91]\), and \(b-2\delta\le a\le b-\delta\), where \(\delta=10^{-4}\). Write \(l=H^{-b},\,v=H^{-a}\). Let \(I\) be any fixed bounded interval of positive length. A source value \(X=x+s\), \(l\le s\le v\), can be sent into \(x+hI\) by adding a prime with \(p=(x+s)/(s-hu)\), \(u\in I\). For all large \(H\), these primes lie strictly above \(x/(3s)\) and at most \(2H^b\). Their interval has length \(\asymp_J |I|h/s^2\). Since \(\log(1/s)/\log H\ge a>.89\), this length is at least \(p^{3/4}\), with room to spare. The prime number theorem in short intervals gives total insertion odds \(\sum1/(p-1)\gg_J |I|h/(s\log H)\). The implied lower constant is independent of \(I\); the threshold in \(H\) may depend on \(I\). Only the classical theorem above exponent \(7/12\) is used, for example D. R. Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan identity*, Canad. J. Math. 34 (1982), 1365–1377, [DOI](https://doi.org/10.4153/CJM-1982-095-9).

Use sources having no occupied prime in \([x/(3s),2H^b]\). All the proposed insertions are then allowed. At any destination the inserted prime is the largest occupied prime at most \(2H^b\), so one can recover it and the source even though the lower endpoint of the exclusion depended on the source. The change of one bit multiplies the product probability by its odds. Summing over the inserted prime gives, for a constant \(c_0=c_0(J)>0\),
\[
 \mu(x+hI)\ \ge\ {c_0|I|h\over\log H}
 \left(\int_l^v {dA(s)\over s}-B_{a,b,H}\right),                       \tag{3}
\]
where \(B_{a,b,H}\) is the \(1/s\)-weighted mass of sources with a prohibited occupied prime.

For a uniform bound on this loss, sum over all prohibited occupied \(q\), then clear it. The cleared source has coordinate \(x+s'=(x+s)/(1-1/q)\). For \(H\) large, \(s\le s'\le10s\), since \(q\ge x/(3s)\) and \(s=o_J(1)\). For a fixed cleared configuration the possible \(q\) are between \(x/(3s')\) and \(2H^b\). Thus dropping the remaining restrictions and using \(1/s\le10/s'\) costs at most
\[
 B_{a,b,H}\ \le\ 10(\log(b/a)+o_J(1))\int_l^{10v}{dA(s')\over s'}
 \ \le\ {1\over4}\int_l^{10v}{dA(s')\over s'}.                         \tag{4}
\]
Indeed \(s'\le10H^{-a}\), and Mertens evaluates the sum of \(1/(q-1)\) between a fixed \(J\)-dependent multiple of \(H^a\) and \(2H^b\), uniformly over the displayed compact range of \(a,b\). The loss outside \([l,v]\) occurs only in the single upper slab \([v,10v]\).

For (2), set \(I=[-1,-1/2]\) and \(b=.90\) fixed. Write \(\beta=b-\delta\), \(J_1(R)=\int_{1/R}^{s_0}s^{-1}dA(s)\). For each large \(H\) one can choose \(v\in[H^{-\beta},H^{-(b-2\delta)}]\) such that
\[
                 \int_v^{10v} s^{-1}dA(s)\ll_\delta J_1(H^\beta)/\log H.
\]
Choose the least-mass slab among \(\gg\delta\log H\) disjoint factor-10 slabs lying inside this range. Its left endpoint supplies the permissible \(a\). By (3), (4) and \(\mu([x-h,x-h/2])\le(D^-+\epsilon)h\) for sufficiently small \(h\),
\[
 J_1(H^b)\le (1+C_J/\log H)J_1(H^\beta)+C_J(D^-+\epsilon)\log H.       \tag{5}
\]
Indeed \([H^{-b},H^{-\beta}]\subset[l,v]\), and three quarters of the integral on \([l,v]\) survives absorption. With \(z=\log(H^b)\), the recurrence for \(J_1(e^z)/z\) has multiplier \((\beta/b)(1+O_J(1/z))\), eventually bounded by a constant less than 1. Iterating to a fixed \(z\)-range and then taking \(\epsilon\downarrow0\) gives the first bound in (2), including \(D^-=0\).

To see the second bound, split \(A(1/R)\) into dyadic shells below \(1/R\). Atomlessness gives
\[
 R A(1/R)\le\sum_{k\ge0}2^{-k}\,J_1(2^{k+1}R).
\]
The already proved limsup bound therefore gives \(\limsup R A(1/R)/\log R\ll_J D^-\). Integration by parts expresses the second integral as \(J_1(R)+R A(1/R)-A(s_0)/s_0\), proving (2). In particular the lower right density is at most \(C_JD^-\).

## Lower mass on every translated window at a supporting centre

Suppose that \(F(z)-dz\), with \(d>0\), has a local minimum at \(x\in J\). Then for all sufficiently small \(s>0\),
\[
       \mu([x-s,x])\le ds,\qquad A(s)\ge ds.                             \tag{6}
\]
In particular (2) holds with \(D^-\le d\). For each sufficiently large \(H\), choose \(b\in[.90,.91]\) with \(H^b A(H^{-b})=O_J(d)\). This follows by averaging \(A(s)/s\) with respect to \(ds/s\) over \([H^{-.91},H^{-.90}]\), whose log-length is \(.01\log H\), using the second part of (2). With this \(b\) fixed, choose \(v=H^{-a}\) by the disjoint-slab argument above. The first part of (2) now bounds the upper-slab integral by \(O_J(d)\), independently of \(H\). The endpoints solve different problems: the value at \(l\) controls integration by parts, and the slab at \(v\) controls the occupied-prime error.

Using (6) throughout \([l,v]\), we find
\[
       \int_l^v {dA(s)\over s}
        ={A(v)\over v}-{A(l)\over l}+\int_l^v {A(s)\over s^2}\,ds
        \ \ge\ d(b-a)\log H-O_J(d).
\]
Substituting this estimate and the upper-slab bound into (3)–(4) proves
\[
 \liminf_{h\downarrow0}{\mu(x+hI)\over h}\ \ge\ c_Jd\,|I|             \tag{7}
\]
for every fixed bounded interval \(I\) of positive length, with one constant depending only on \(J\). This includes negative, positive and cross-centre translates. The clean-source restriction is applied before insertion, so (7) needs no upper bound on the mass of the target interval.

Such centres exist in every open subinterval of \(\operatorname{int}J\), for every \(d>0\). Finite Euler ratios are dense: starting at 1, greedily accept a prime when the product stays strictly above a prescribed target. Infinitely many primes are rejected, and each rejection at \(p\) leaves a gap at most \(1/p\). Each attained ratio \(r=R_n\) has infinite left density. For \(H\) large, specifying exactly \(n\) through \(H^2\) has probability \(V(H^2)/\varphi(n)\gg_n1/\log H\). The independent later log-tail has mean \(O(H^{-2})\), is strictly positive almost surely, and sends the ratio into \([r-H^{-1},r)\) with probability tending to one. Thus \(G(z)=F(z)-dz<G(r)\) on a whole punctured left neighbourhood. In that neighbourhood take \(u\) with \(F'(u)=0\), which exists by singularity; then \(G(u+t)<G(u)<G(r)\) for small \(t>0\). The minimum on \([u,r]\) is interior. Such a minimum cannot itself be attained, by (6).

## Obtaining flat windows and fixing the centre

Fix an arbitrary open interval inside \(\operatorname{int}J\), and a supporting centre \(x\) in it. Along any sequence \(h_n\downarrow0\), the measures \(\nu_n(B)=\mu(x+h_nB)/h_n\) have, after extracting a subsequence, a vague limit \(\nu\) on \((-2,0)\). Compact tightness here is immediate from (6), since the total mass on \((-2,0)\) is at most \(2d\). No tightness on the positive half is required. By (7), \(\nu\ge c_Jd\,du\) there: apply the closed-interval upper Portmanteau inequality on compact subintervals together with the lower estimate, then exhaust open intervals. Also \(\nu((-1,0))\le d\), by integration against continuous compactly supported minorants and (6).

The Lebesgue differentiation theorem now supplies a nonatomic point \(z\in(-1,0)\) at which the derivative of \(\nu\) with respect to length exists with value \(L\in[c_Jd,2d]\). Indeed the absolutely continuous density has integral at most \(d\) on this interval of length 1, and the singular part has derivative zero almost everywhere. At \(z\), the normalized distribution-function increments of \(\nu\) converge to \(Lu\) uniformly on each compact set of \(u\), by monotonicity and a finite grid.

Given any \(k\) and positive tolerance, choose a grid in \([-k,k]\) fine enough for the slope bound \(2d\). Take \(r>0\) sufficiently small that \(z+r[-k,k]\subset(-1,0)\) and the normalized increments of \(\nu\) approximate \(Lu\) on the grid. Avoid the countably many \(r\) for which a grid endpoint \(z+ru\) with \(u\ne0\) is an atom. Vague convergence of interval masses with these continuity endpoints now transfers the same approximation, with arbitrarily small additional error, to \(\nu_n\) for large \(n\). Here \(r\) is fixed before \(n\to\infty\). Monotonicity extends the grid estimates to \([-k,k]\). In the original coordinates the centre is \(x+h_nz\) and the scale is \(h_n r\), so these flat windows occur in the original arbitrary open interval, at arbitrarily small scales.

For fixed \(d>0\) and integer \(k\ge1\), take the union over \(0<h<1/k\) and \(L\in[c_Jd,2d]\) of the centres where
\[
 \sup_{|u|\le k}\left|{F(z+hu)-F(z)\over h}-Lu\right|<1/k .
\]
This set is open by continuity of \(F\), and the previous paragraph proves density in \(\operatorname{int}J\). Intersect over \(k\) and all positive rational \(d\). At each point of the resulting dense \(G_\delta\), for each such \(d\) choose the witnessing scales and pass to a subsequence on which their slopes converge. This proves (1) with one fixed centre. The set of finite slopes satisfying (1) at a fixed centre is closed by a diagonal choice of scales for successive compact test intervals. Approximating any positive real \(d\) by positive rationals therefore gives a slope in the stated closed interval. This concludes the proof.
