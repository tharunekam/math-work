# Every projective plane has short weight at most 31

In a regular ternary completion with 109 selected vector hosts, 112 short axes forming a cap, total short weight 108 and host degree \(1+3w_s\) at a short axis, write \(W(K)\) for the total weight on a projective plane \(K\). Then **\(W(K)\le31\)**. The proof treats every projective plane, including unselected planes. Its finite counts do not require a computer search.

Each nonshort axis belongs to exactly one host; every host is a projective plane with 13 points, four of them shorts. Distinct hosts share at most a point. We use the established hyperplane identity \(W_H=24+3A_H\), where \(A_H\) counts the hosts contained in \(H\). [Original incidence and hyperplane identities](../CAP-SECTIONS.md)

## Reduction to a heavy quadrangle

Two positive shorts of total weight \(v\) miss respectively \(108-9w_i\) of the other shorts as neighbors. There are at least \(v+2\) zero-weight shorts since each remaining positive has weight at least one. At most two zeros can be neighbors of both: a zero is on just one host, and at most one host contains both positive shorts. Thus \(v+2\le218-9v\), giving \(v\le21\). The same bound holds for a pair containing a zero, since an individual weight is at most 12. Summing pair inequalities gives a weight of at most 31 on any three shorts.

Suppose \(W(K)\ge32\). A ternary projective plane contains at most four cap points, so its short set \(U\) is a quadrangle. Call a host exceptional if it misses \(U\), and write \(b\) for their number. The \(4+3W(K)\) incidences with \(U\) exceed the number of distinct hosts meeting \(U\) by at most three. If \(K\) is selected, it accounts for all three extra incidences. Otherwise at most one pair in each of the three opposite-pair matchings can be witnessed by a host, since the two joining lines meet at a nonshort point, which belongs to a unique host. Consequently
\[
 d=36-W(K)\in\{0,1,2,3,4\},\qquad b\le3d,\qquad W_{\rm out}=72+d .
\]
[Opposite-secant proof](../support31/OPPOSITE-SECANT-BOUND.md)

## Counting ordinary and short exceptional incidences in a fibre

Split the ambient seven-dimensional vector space as \(K\oplus Y\), with \(\dim K=3,\dim Y=4\). Projective points outside \(K\) over a fixed projective \(y\in Y\) have 27 lifts, represented by \((k,y)\) after fixing a vector representative of \(y\). Define \(F,I,S\) in this fibre to be the total short weight, the number of ordinary exceptional-host incidences, and the number of exceptional-host incidences at shorts. These last two counts include multiplicity. Each exceptional host meeting \(K\) in vector dimension \(e\in\{0,1,2\}\) contributes \(3^e\) ordinary incidences at every direction of its projection. Call \(e=0\) hosts graph hosts.

At a positive short of weight \(w\), at most four incident hosts are nonexceptional: two hosts cannot share this short and the same point of \(U\). Thus there are at least \(3(w-1)\) exceptional incidences there. If \(t\) is the number of positive shorts in the fibre, \(3(F-t)\le S\). Each nonexceptional host has at least three ordinary incidences there per short incidence: if it meets \(K\) in a point, the three lifts are an affine line with a short point at infinity, so at most one lift is short; if it meets \(K\) in a line, its nine lifts include at most the three remaining shorts of that host. The two total incidence counts therefore give
\[
 3(t+3F-S)\le 27+3F-I,\qquad 9F\le27-I+4S.                 \tag{1}
\]
In particular \(I\ge9\) implies \(F\le2+S/2\).

Choose quadrangle coordinates \(e_1,e_2,e_3,(1,1,1)\). The three independent exterior forms have coefficients \((1,1,-1),(1,-1,1),(-1,1,1)\). Their projective kernels together contain all nine nonshort points of \(K\); no point is in all three. For any one form \(\lambda\), let \(N_t\) count the short weight at lifts with \(-\lambda(k)=t\). For an exceptional host projecting to \(y\), an extension of \(\ker\lambda\) can contain it only if \(\lambda\) annihilates its intersection with \(K\). If eligible, add \(3^e\) to \(c_t\) at its unique forced level \(t\). Write \(C=\sum_t c_t\). The hyperplane identity summed over each level of the extension pencil gives
\[
                 3N_t-c_t=F-C/3.                            \tag{2}
\]
Indeed \(3(N_t-N_u)=c_t-c_u\) by summing over the 27 ambient linear extensions with each forced value at \(y\); all other fibres contribute equally to both sums, as do exceptional hosts whose projection misses \(y\). Eligible hosts through \(y\) occur \(3^{1+e}\) times at their forced level. The constant follows by summing over \(t\). In particular \(C\equiv0\pmod3\) and so the number of graph hosts projecting to \(y\) is divisible by three. Thus \(I\) is always a multiple of three. [Detailed pencil count](PLANE-WEIGHT-33.md)

## Small ordinary incidence counts

**\(I=0\).** Every positive has weight one and (1) gives \(F\le3\). Equation (2) gives equal totals on the three levels for each exterior form. If the weight were positive, three distinct shorts each of weight one would occur once in each level for each of the three independent forms. Their \(K\)-coordinates would sum to zero. Their common quotient coordinate also sums to zero over \(\mathbb F_3\), giving a forbidden collinear triple. Thus \(F=0\).

**\(I=3\).** A single dimension-one exceptional host is impossible. An exterior form through its centre has \(C=3\) with all three incidences at one level and forces \(F\equiv1\pmod3\) by (2). A form missing its centre has \(C=0\) and forces \(F\equiv0\pmod3\). Thus there are three graph hosts. For each exterior form their counts \(c_t\) are all congruent by (2), hence are \(1,1,1\) or \(3,0,0\) in some order. The first case requires \(F\equiv0\pmod3\); the second requires \(F\equiv1\pmod3\). All three exterior forms must therefore use the same case. In the first case the three graph lifts are distinct, all positive shorts have weight one, \(F\le4\) by (1), and the candidate \(F=3\) gives the same forbidden balanced triple as above.

In the second case the three graph lifts coincide at one point \(p\), since all three form values agree. This point is a positive short by its incidence multiplicity. Here \(F=1\) or 4. If \(F=4\), formula (1) forces \(S=3\) and its first inequality gives \(t\le3\), while \(3(F-t)\le S\) gives \(t\ge3\). The only possible marks are a weight two at \(p\) and two weight ones at distinct points. By (2), each exterior form sees total weights two at the level of \(p\) and one at each other level. Subtracting one copy of \(p\) gives the same forbidden balanced triple. Hence \(F=1\) with \(S=3\) in the positive case, and in all cases \(F\le S/2\).

**\(I=6\).** We show \(F\ne3\). If all ordinary incidences are graphs, every exterior form has \(C=6\). Equation (2) with \(F=3\) forces \(c_t\equiv2\pmod3\), hence exactly \(2,2,2\) and \(N_t=1\) at each level. This again gives the forbidden balanced triple. If a dimension-one exceptional host occurs, take an exterior form through its centre. Since there are at most six total incidences, \(C=3\) or 6 and the chosen host contributes three to a single \(c_t\). For \(C=3\), (2) forces all \(c_t=1\), and for \(C=6\) it forces all \(c_t=2\), both impossible. This covers every possibility at \(I=6\).

For \(I=6\), (1) now implies \(F\le2+S/2\). It is immediate for \(F\le2\); for \(F=4\), (1) requires the integer \(S\ge4\); and for \(F\ge5\), \(4S\ge9F-21\ge8F-16\).

## The global contradiction

Let \(L\) count the quotient directions with \(I\ge6\). Summing the bounds gives
\[
 W_{\rm out}\le2L+\tfrac12\sum_y S_y=2L+2b,\qquad 6L\le\sum_y I_y\le13b .
\]
Every exceptional host contributes its four outside shorts exactly once, and at most its 13 ordinary points. Thus \(72+d\le19b/3\le19d\). For \(0\le d\le3\) this is impossible. If \(d=4\), the inequalities force \(b=12,L=26,\sum_y I_y=156\), with \(I_y=6\) at these 26 directions and zero elsewhere. Every exceptional host is disjoint from \(K\), since it has contributed all 13 points outside \(K\).

The 12 projected host planes in \(\operatorname{PG}(3,3)\) form a multiset. Take any participating plane of multiplicity \(m\). Each of its 13 points has incidence six, for 78 incidences. Another projected plane intersects it in four points unless it is identical, so the same sum equals \(13m+4(12-m)=48+9m\). No integer \(m\) satisfies the equality. This excludes \(d=4\) and proves the bound.
