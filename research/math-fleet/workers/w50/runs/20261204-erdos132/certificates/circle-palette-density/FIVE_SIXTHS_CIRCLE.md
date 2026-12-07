# Recovering dense concentric circles from an \(n^{5/6}\)-point circle

Fix \(C_0>0\). There are constants \(C_1,c,L>0\), depending only on \(C_0\), with the following property. Suppose \(n\) sites determine at most \(C_0n\) distinct positive distances and some circle contains at least \(C_1n^{5/6}\) sites. Then a circle with the same center contains at least \(cn\) sites, and the entire set is contained in at most \(L\) positive-radius circles about this center, together with the center itself if present. The published \(5/6\) theorem concerns the regime \(D=o(n)\). Here the coefficient \(C_0\) is arbitrary and the conclusion describes the sites' other radii.

When \(R\le n\), the total pair budget gives \(D<3n/2\). The dense-circle rarity results on W50 then apply with an absolute positive-density circle even under this weaker initial occupancy. In particular their \(R\ge n/2-O(1)\) and their bound of at most three positive radii under \(R\le n\) extend to this threshold. Configurations with \(R>n\) automatically satisfy the stated lower bound for \(R\).

## Localized equal-spoke count

Scale the marked circle to have radius one; write \(h\) for its full population. Delete a possible center from observer counts. For an unmarked positive-radius observer \(p\), every distance to the \(h\) marked sites is attained at most twice. Sheffer, Zahl and de Zeeuw's incidence estimate at the end of the proof of their Theorem 1.5 bounds the number \(Q_2\) of quadruples \((a,p,b,q)\), with marked \(a,b\), unmarked observers of **different radii** \(p,q\), and equal spoke lengths, by
\[
 Q_2\ll h^{8/7}n^{12/7}+h^2+n^2.
\]
This upper estimate precedes their use of an \(o(n)\) distance set. With different radii the two segments cannot be the very same segment. [A. Sheffer, J. Zahl and F. de Zeeuw, *Few distinct distances implies no heavy lines or circles*, Section 4, final estimate of \(Q^{(2)}\)](https://arxiv.org/pdf/1308.5620)

Set \(t=n^{4/5}\). For sufficiently large \(n\), \(h>t\). Let \(N\) count sites on positive circles of population at most \(t\). Their \(hN\) marked spokes have at most \(D\) values and hence at least \(h^2N^2/D\) ordered equalities. Equal-radius observers account for at most \(2htN\), by fixing the first observer and marked endpoint, choosing at most \(t\) other observers on that same circle, and intersecting two circles for the other marked endpoint. Therefore
\[
 N/n\ll_{C_0} t/h+(n^{5/6}/h)^{3/7}+\sqrt{1/n}+\sqrt n/h.
\]
Consequently an arbitrarily large fixed proportion of all sites can be put on circles of population \(>t\), by making \(C_1(C_0)\) large enough. If \(h/n^{5/6}\to\infty\), the excluded proportion tends to zero.

## Variable anchor sites

There are \(M\le n/t\) thick positive radii. Fix an integer \(b> 5(C_0+1)\). If \(M<2b\), a thick circle already contains a positive proportion of all sites. Otherwise choose as anchors the \(b\) smallest thick populations. The other thick radii are targets. Their total population is at least half of the thick mass, hence at least \(0.45n\) if the constants above ensure at least \(90\%\) is thick.

For every pair made of an anchor radius and a target radius \(i\), choose independently a uniform site from that anchor. Even when the same anchor radius serves several targets the choices are independent and may coincide. The palette of distances from the pin to the \(w_i\)-site target contains at least \(w_i/2\) values. Every chosen anchor–target type is a different unordered pair of positive radii, since the two index pools are disjoint.

For two selected types \(\{r,s\}\ne\{r',s'\}\), a target pair at angles \(x,y\) and pins at angles \(a,b'\) give an equality precisely when
\[
    \cos(x-a)=A+B\cos(y-b'),\qquad B=r's'/(rs)>0 .
\]
Here \(A=(r^2+s^2-r'^2-s'^2)/(2rs)\). The case \((A,B)=(0,1)\) would force the unordered radius pairs equal by equality of their squared sums and products. On a principal branch let \(f(z)=\arccos(A+B\cos z)\). Its second derivative, apart from a positive factor on the interior \(0<z<\pi\), has numerator
\[
     -AB\cos^2z + (1-A^2-B^2)\cos z-AB .
\]
This is a nonzero polynomial in \(\cos z\), so \(f\) has at most three intervals of strict curvature. The principal domain is an interval because \(A+B\cos z\) is decreasing. After splitting signs and integer wraps of variables in \([0,2\pi)\), the graphs for all pin pairs split into an absolute constant number of families of translates of a single strictly convex or concave graph. On one such family distinct pin pairs give distinct translates, and any two meet in at most one point: on their overlapping interval the difference of nonvertical translates has a strict constant sign of derivative. Equal horizontal shifts with different vertical shifts are disjoint. Cut endpoints can either be included by endpoint continuity or counted separately, with at most an absolute number of incidences per pin pair for those isolated parameters.

For target radii of populations \(w_i,w_j\) there are \(T=w_iw_j\) possible target angle pairs (also if \(i=j\)). For their two source radii the number \(L'\) of possible pin pairs is at least \(t^2\). The pseudoline incidence theorem in each family bounds the expected overlap of the two pinned palettes by \(O(T^{2/3}(L')^{-1/3}+T/L'+1)\). Counting matching target sites may count a common length more than once, which is a valid upper bound. Hence across the \(bM\) selected types the total expected pairwise overlap is
\[
 O_b\!\left(t^{-2/3} \Big(\sum_i w_i^{2/3}\Big)^2
               +n^2/t^2+M^2\right)
 \ \ll_b\ n^2/t^{4/3}+n^2/t^2=o(n).
\]
Indeed \(\sum_iw_i^{2/3}\le M^{1/3}n^{2/3}\). For a deterministic choice with at most this overlap, the union has at least \(b(0.45n)/2-o(n)>C_0n\) values, a contradiction. Thus \(M<2b\) and a positive-radius circle has population at least \(0.9n/(2b)\). At \(C_0=1.5\) one can instead take six anchors if \(M\ge24\), retaining at least three quarters of the thick mass and giving the same contradiction.

## Bounding every occupied radius

For completeness, in a circle of size \(u\ge cn\) write \(U\) for the circle-point angular residues. Its difference set has at most \(2D+1=O_{C_0}(n)\) elements because its internal chord lengths determine unsigned angular differences. Choose one pin on each of any fixed number \(s\) of occupied positive radii other than this dense radius. Between each pair of pin palettes, the same cosine relation holds, now with those pins fixed, while both targets vary over the dense circle. On each of the boundedly many strict-curvature branches, common lengths correspond to points \((x,y)\) on a fixed strict-curvature graph, with \(x,y\) signed shifts of angles of \(U\). Translate every such point and the graph by independent oppositely signed angles of \(U\) on the two axes. The full set of translated target pairs has \(O_{C_0}(n^2)\) elements, because both coordinate sumsets project into \(U-U\) and fixed bounded real lifts contribute only a constant factor. There are \(u^2\) distinct graph translates. If the common set has \(I\) points on this branch then it produces \(Iu^2\) incidences; any one graph translate has fixed translation parameters, so different common points give distinct incidents on it. The pseudoline bound gives \(I=O_{c,C_0}(n^{2/3}+1)\). Thus the \(s\) pin palettes each of size \(\ge u/2\) have a union of size \(su/2-O_{c,C_0,s}(n^{2/3})\). Taking \(s> 3C_0/c+2\) contradicts \(D\le C_0n\) for large \(n\). This bounds all positive radii, including those omitted as thin. Enlarging constants covers the finitely many smaller \(n\). The known positive-density result on W50 then transfers to the whole configuration without deleting any sites.

This is an ordinary proof using the cited incidence estimate and the pseudoline theorem. The comparison of curvature branches, random-pin independence, and the \(n^2/t^{4/3}\) summation were independently checked by the W50 affine-direction worker.
