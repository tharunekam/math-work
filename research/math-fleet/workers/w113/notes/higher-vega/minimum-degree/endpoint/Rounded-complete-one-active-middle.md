# The entire rounded one-active middle polytope

Assume the graph, induced tight six-cycle, single active outer diagonal, and in-polytope parameters of [the rounded selector theorem](Rounded-six-landmark-selector-atlas.md). Write \(n=3k+r\), \(r=1,2\). **For \(n\ge32456r\), all 264 terminal tetrahedra of the original middle polytope admit an ordinary floor-half inducing strictly fewer than \(n^2/50\) edges.** The same threshold therefore applies across the 238 original selector tetrahedra and the 26 structural charts. This conclusion concerns the stated polytope; the rounded graph's degree constraints alone are not asserted to imply its membership.

Use that theorem's rescaling of the actual nine classes. The change of weights has total variation \(d\le7r/(2n)\) and every original vertex has ideal weighted degree at least \(1/3-e\), \(e=23r/(6n)\). For a normal outer vertex the deficit sharpens to \(e_P=10r/(3n)\), and for a normal internal vertex to \(e_X=17r/(6n)\). A vertex with landmark mask \(S\) cannot see any type meeting \(S\). Sum only the positive original-to-ideal capacity losses on types disjoint from \(S\), then add the original degree deficit \(r/(3n)\). Enumeration of all 79 and 1,444 defect states gives these exact maxima at both residues. Set \(T=t_0,\ u=t_1\ge v=t_2,\ J=u+v,\ D=1/3-2T,\ X=X_0\), and let \(P=A_0B_0\), \(Q=X_1X_2\). In the 26 remaining chart tetrahedra every closure satisfies
\[
       T-J\ge1/768,\qquad T+D+v-2J\ge1/768,\qquad
       6\max(u,v)\le61/128.
\]
These are genuine minima and upper bounds on the original rational vertices.

### When the opposite core pair is empty

The union of \(X_1,X_2\) and the entire outer \(A\)-parity has mass \(2/3-T\ge1/2\). Its only possible edges are the two vertical pairs of costs at most \(u(1/3-T-v)+v(1/3-T-u)\). Trimming to half only improves the bound. Every polarized vertex-pair coefficient on all 26 charts is at most \(31/2048\). The physical half therefore costs at most \(31/2048+d/2\).

### The two partitions when both pairs have edges

The ideal side masses of \(P\) are \(T,T\); those of \(Q\) are \(T+D-v,T+D-u\). Denote the four masses of vertices isolated in their designated pair by \(a,b,c,f\) in this order. The two outer endpoints of a \(P\) edge have horizontal degrees totaling at least \(1/3-J-2e\) by disjointness of their \(X\) neighborhoods. Thus any nonisolated endpoint misses at most \(J-D+2e\) opposite mass, and \(a+b\le J-D+2e\). For a \(Q\) edge write \(l,l'\) for its two opposite missing masses. Its endpoints need at least \(T-u+l-e,\ T-v+l'-e\) neighbors in \(X\). Their disjointness gives \(l+l'\le D+2e\), so \(c+f\le D+2e\).

Every vertex of \(X\) has at most \(D+2e\) neighbor mass in at least one of the two \(Q\) sides. If it sees a nonisolated vertex on the other side, triangle-freeness gives this directly; otherwise choose a side where it only sees isolates. Hence it needs at least \(T+v-D-3e\) neighbors in \(P\). Meeting nonisolated vertices in both \(P\) sides would bound that total by \(2(J-D+2e)\), violating \(T+D+v>2J+7e\). With at most one nonisolated \(P\)-side, its total \(P\) degree is at most \(T+J-D+2e\). Its required \(Q\) mass is therefore at least \(T+2D-J-3e>2(D+2e)\); meeting nonisolated vertices in both \(Q\) sides is also impossible. The strict inequalities hold for the stated \(n/r\).

Assign each point of \(X\) to its one allowed nonisolated \(P\) side and \(Q\) side, breaking empty choices arbitrarily. Each nonisolated side has a neighbor in \(X\): in \(P\) the needed mass is at least \(T+D-J-e>0\), and in \(Q\) at least \(T-u-e>0\). Thus the occupied \(2\times2\) support has a perfect matching. Relabel the \(P\) rows to make both diagonal quadrants occupied. The sixteen site classes now have exactly the allowed support of the [original 44-edge template](../C6-entire-active-template.md). It is enough that this template contains the actual edges.

### Quantitative rounding of the sixteen capacities

Put \(w_4,w_5,w_6,w_7\) for the four quadrant masses in row-major order. Their row sums are \(R_0,R_1\), column sums \(C_0,C_1\). At the occupied diagonal quadrants the degree bound gives \(b+f\ge v-e,\ a+c\ge u-e\). The earlier two upper bounds then put \(a+c-u,\ b+f-v\) in \([-e,5e]\), and put \(a+b-(J-D),c+f-D\) in \([-4e,2e]\). Degree at nonisolated \(P\) and \(Q\) endpoints gives
\[
 R_0\ge T+D-J+b-e,\quad R_1\ge T+D-J+a-e,\qquad
 C_0\ge T-u+f-e,\quad C_1\ge T-v+c-e .
\]
In particular, \(w_5-w_6\) differs from \(c-f\) by at most \(15e\). If \(f>0\), an isolated \(X_2\)-point has available mass at most \(x_0+2v\), giving \(u-v\le e\). In this approximately symmetric branch simultaneously swap row and column labels, if needed, to arrange \(c\ge f\); either order of \(u,v\) then has difference at most \(e\). If \(f=0\) keep the original order, and again \(c\ge f\).

The rounded parameters are constructed explicitly. Retain the symmetric or asymmetric branch chosen before relabeling. Set \(U=V=(u+v)/2\) in the former and \(U=u,V=v\) in the latter. When either off-matching quadrant is empty, set \(M=0,\ C=\min(c,U),\ F=\min(f,U)\) in the symmetric branch, and \(C=\min(c,u),F=0\) otherwise. When both off-matching quadrants are occupied, \(a+f\ge v-e,\ b+c\ge u-e\). In the symmetric branch set \(C=F=\min((c+f)/2,U)\) and \(M=\min(w_6,1/6-U)\). Otherwise set \(C=u-v,F=0\) and \(M=\min(w_6,1/6-(3u-v)/2)\).

In each branch set \(T'=1/6-(C+F)/2,\ A'=U-C,\ B'=V-F,\ P'=T'-A',\ Q'=T'-B'\). The nominal sixteen capacities are
\[
 (P',Q',Q',P',T'-U+F-M,\ C-F+M,\ M,\ Q'-M,\ A',U,V,B',U,V,C,F).
\]
They belong respectively to an original A1, A2, B1 or B2 domain. The [rational linear-combination verifier](verify_rounded_16site_duals.py) checks feasibility and signed coordinatewise errors using the actual outer and core deficits. The two isolate-sum bounds lose at most \(2e_P,2e_X\); a quadrant or column bound loses \(e_X\), and a row bound loses \(e_P\). An occupied \(X_2\) isolate forces \(|u-v|\le e_X\) after relabeling. These bounds are homogeneous in \(r/n\). For each support and clipping choice, sum the positive-coordinate caps on a subset and the negative caps on its complement. Actual deviations sum to zero, so twice the smaller sum bounds the \(L^1\) change for that sign pattern. Exact finite subset maximization gives \(773r/(6n)\) across all cases. The verifier uses 960 rational target certificates in 18 support and clipping cases. Its default mode requires only the standard library and checks every coefficient of the [supplied exact duals](rounded-16site-duals.json).

The \(L^1\) capacity change is at most \(773r/(6n)\). The physical and nominal capacities live on the same finite allowed host, so clipping/refilling its sparse half costs at most one quarter of this \(L^1\) error. A nominal empty physical fiber can be handled as an unused site during the final clip. The original 3,303-simplex proof gives an unordered cost at most \(17/900\), and the final transport to the original graph adds \(d/2\). Thus the true cost is at most
\[
                \frac{17}{900}+\frac{815}{24}\frac rn
                       <\frac1{50}\qquad(n\ge32456r).
\]
Coordinate transfer on a single site costs no further energy because the host bounds every actual pair of links.

### The central box without a singleton assumption

The bound \(391/20000+17r/(25n)\) on the [central box](Rounded-six-landmark-defects.md) in fact holds for **all** allowed singleton defects at \(n\ge1512r\). If the higher matching endpoint \(a\in A_0\) has no normal \(X_0\)-neighbor, use its exceptional common neighbor \(w\) with landmark \(E_0\), of singleton type \(\{E_0\}\). Put \(N_{\rm exc}\le2r\) for the number of exceptional vertices. The \(B\)-parity contains at least \(k-N_{\rm exc}\) neighbors of \(a\). Hence the \(B\)-neighbors of \(w\) number at most \(ns+r/2-k+N_{\rm exc}\). It has at most \(nT+r/2\) other normal outer neighbors, all in \(A_0\); all its normal internal neighbors lie in \(X_1\cup X_2\). They form an independent set of mass at least \(2/3-s-T-17r/(3n)\). This equals \(D_0+x_0^*/2-17r/(3n)\), with \(D_0=1/3-2T+x_0^*/2\) and \(x_0^*=1/3-J\). Here \(x_0^*/2\ge2/75\), more than the error at \(n\ge1512r\). The established true central selector and its strict bound follow using \(w\).

### End-to-end replay

Run `python3 verify_rounded_middle.py` from this directory with the two original atlases in their registered locations. The [complete replay](rounded-middle-replay.json) rechecks the first 238 tetrahedra and their 4,680 model bounds, the 26 chart hulls and their empty-pair controls, the rounded rational duals, and all 33,030 controls of the independent original four-domain checker. It authenticates that checker and its packet by Git blob and SHA256, and verifies total relative volume exactly one.
