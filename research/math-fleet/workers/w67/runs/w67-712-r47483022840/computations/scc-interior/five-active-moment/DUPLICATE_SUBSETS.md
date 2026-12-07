# Six face subsets exclude 103 duplicated-neighbourhood five-active families

Assume a support-minimal stationary counterexample to the bipartite square-cover inequality at coefficient eight. Use \(P=2Z<1\), active domination and the general stationary and merging consequences established in the adjacent SCC notes.

Let the active vertices be \(a,c\) in the first part and \(b,d,e\) in the second. Suppose \(b,e\) have the same active neighbourhoods,

\[
a\to b\to c\to d\to a,\qquad a\to e\to c.
\]

Use weight and residual orders \((A,C,B,D,E)\) and \((\alpha,\gamma,\beta,\delta,\varepsilon)\).

## Active face families

An inclusion-minimal square cover consists of directed-path faces. The seven eligible active faces are

\[
acb,\ acd,\ abd,\ cbd,\ ade,\ ace,\ cde
\]

in increasing powers of two. The two active squares have face masks 15 and 114. They share exactly the face \(acd\). Inclusion-exclusion gives

\[
2^7-2\cdot2^3+1=113
\]

complete active missing-face families meeting both squares.

The twin swap \(b\leftrightarrow e\) exchanges \(acb\) with \(ace\), \(abd\) with \(ade\), and \(cbd\) with \(cde\), while fixing \(acd\).

## Geometric and stationary bounds in this orientation

Write \(x,y\) for the full first- and second-part masses. Active domination implies

\[
x\le3-\beta-\delta-\varepsilon-C,\qquad
y\le2-\alpha-\gamma.
\]

For the first bound, \(c\) is counted in both outgoing neighbourhoods of \(b,e\). Thus the first-moment row is

\[
Z-1+(2-\beta-\delta-\varepsilon-C)(1-\alpha-\gamma)\ge0.
\]

The active outgoing masses and incoming residual masses are

\[
U^S=(B+E,D,C,A,C),\quad
I=(D\delta,B\beta+E\varepsilon,A\alpha,C\gamma,A\alpha).
\]

For any specified subset \(F\) of missing active faces, the stationary bound is \(6I_i-3r_i^2-8m_i(F)\ge0\). The active outgoing excess is nonnegative and is bounded above by the corresponding opposite inactive mass upper bound.

The unique active predecessors apply to vertices \(a,b,d,e\), with predecessors \(d,a,c,a\) respectively. If \(j\) is that predecessor, put \(g=6r_j-8m_{ij}(F)\) and let \(f_i\) be the missing active marginal from specified faces avoiding \(j\). Then

\[
p_jg\ge3r_i^2+8f_i.
\]

In particular \(g\ge0\), \(g\ge3r_i^2+8f_i\), and

\[
d^2g+3n^2p_j-6nd\,r_i\ge0
\]

for positive integers \(n,d\), by multiplication by \(p_j\) and the square \(3(dr_i-np_j)^2\).

The side-cost tangents, generic same-part directional merger rows and scalar squares retain their formulas from RECEIVING_BOTH_COMPLETE.md, with this orientation and these full-part upper bounds.

## Twin-merger restrictions

Let \(\Delta=1-2Z>0\). For the single-vertex deletion inequality, the incoming upper bound is at most one for \(a,c\) and at most two for \(b,d,e\). Hence \(\Delta\le3p_i^2\) in the first part and \(\Delta\le6p_i^2\) in the second.

The twins \(b,e\) have identical active outgoing sets. The same-part merger inequality gives

\[
\Delta\le3B^2(1-\varepsilon-C),\qquad
\Delta\le3E^2(1-\beta-C).
\]

Indeed, when moving \(b\) into \(e\), the active distinguishing mass is zero and the inactive directional loss is at most \(U_e-C\). The reverse merger is symmetric. Dropping the nonpositive missing-pair term gives the displayed bounds. They imply \(\Delta\le3B^2,3E^2\). Since \(B,E\le1\) and the directional upper bounds are nonnegative, they also imply \(\Delta\le3B(1-\varepsilon-C)\) and \(\Delta\le3E(1-\beta-C)\). The retained product row \(\Delta\le6BE\) follows from the two single-vertex deletion bounds.

## Exact subset certificates

| Required face mask | Selected rows | Strict integer gap |
| --- | --- | --- |
| 3 | 35 | 14,519,299,680 |
| 6 | 42 | 2,279,300,917 |
| 10 | 38 | 5,821,544,629 |
| 17 | 56 | 187,235,272 |
| 24 | 50 | 3,774,511,470 |
| 105 | 32 | 104,441,097 |

The missing-face-dependent premises use a lower bound from a specified subset. Each certificate therefore remains valid for every complete active family containing its required mask or the twin swap of that mask.

The six certificates cover 103 complete masks. Ten remain,

\[
2,\ 20,\ 33,\ 40,\ 41,\ 65,\ 72,\ 73,\ 97,\ 104.
\]

The independent semantic evaluator reconstructs all 253 polynomial rows from the displayed orientation and mathematical premises. Exact interpolation recovered 16,698 integer coefficients, each matching the separate symbolic discovery arrays. BigInt combination proves every strict unit-box contradiction, and the verifier enumerates all 113 admissible masks.

The standalone replay command is

\[
\texttt{node verify\_duplicate\_subsets.mjs}.
\]

The initial exact replay used the isolated JavaScript runtime during the native workspace outage. Kernel formalization remains pending.
