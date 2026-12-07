# Unique active predecessors exclude 28 receiving-both face families

Use the coefficient-eight receiving-both five-active pattern and the stationary, support-minimal premises of FIVE_ACTIVE_QUADRATIC_EXCLUSIONS.md. The active vertex order is \(a,c,b,d,e\), the face bits are \(acb,acd,abd,cbd,ade,cbe\), and \(Z=\sum_{i\in S}p_ir_i<1/2\).

## The predecessor inequality

Each of the four core vertices \(i\) has a unique strictly active incoming vertex \(j\). Their predecessor map is

\[
a\leftarrow d,\qquad c\leftarrow b,\qquad b\leftarrow a,\qquad d\leftarrow c.
\]

Let \(F\) be any specified subset of the active missing faces. Define

\[
m_{ij}(F)=\sum_{\substack{k\in S\\\{i,j,k\}\in F}}p_k.
\]

Stationarity at \(i\) gives

\[
6p_jr_j=3r_i^2+8M_i
\ge3r_i^2+8p_jm_{ij}(F).
\]

Since \(p_j>0\) and \(r_i>0\),

\[
\boxed{6r_j>8m_{ij}(F).}
\]

The certificates use the weak linear inequality \(6r_j-8m_{ij}(F)\ge0\). They also use the weak violation inequality \(1-2Z\ge0\).

## Exclusions independent of weight orders

The six required face masks below yield exact contradictions. A required mask represents a subset of active faces known to be missing. Additional missing faces are allowed.

| Required mask | Active missing faces required | Selected rows | Integer gap |
| --- | --- | --- | --- |
| 7 | \(acb,acd,abd\) | 37 | 14,806,911 |
| 13 | \(acb,abd,cbd\) | 38 | 20,673,328 |
| 19 | \(acb,acd,ade\) | 33 | 4,305,820 |
| 53 | \(acb,abd,ade,cbe\) | 36 | 2,260,912 |
| 54 | \(acd,abd,ade,cbe\) | 35 | 2,884,011 |
| 60 | \(abd,cbd,ade,cbe\) | 30 | 3,754,749 |

Every face-dependent row uses \(F\) to lower-bound a missing marginal or a missing pair marginal. Consequently every such row remains valid upon requiring further missing faces. The unit-box constraints, active outdegree constraints, first moment, single-vertex deletion and same-part merging conditions retain their usual hypotheses. Multiplication by a coordinate or its complement preserves a nonnegative linear row.

Each certificate applies directly to every complete active family containing its required face subset. The simultaneous swap \(a\leftrightarrow c,\ b\leftrightarrow d\) gives the same conclusion for the renamed subset. The sixty complete families have at least one of the first four bits. Enumerating containment gives exactly twenty-eight excluded complete masks,

\[
\begin{gathered}
7,11,13,14,15,19,23,27,29,30,31,35,39,43,\\
45,46,47,51,53,54,55,57,58,59,60,61,62,63.
\end{gathered}
\]

In particular, a surviving family contains at most two missing faces of the core square. Thirty-two complete families remain. Earlier exact order-subcell exclusions can still apply within these families.

## Exact independent replay

The solver-free verifier reconstructs every semantic quadratic polynomial and interpolates its constant, linear, square and cross coefficients exactly. It checks all 209 nonnegative integer row combinations against the 65-dimensional unit box. Every coefficient agreed with the separate symbolic discovery arrays, giving 13,794 independent integer comparisons.

The verifier rejects any order-dependent row. Its six strict BigInt box contradictions therefore need no split on the active weights and no mixed-square minimum selection. It also enumerates every face mask and checks the exact superset and symmetry coverage.

Each row is valid for all configurations satisfying the stated mathematical hypotheses. The integer contradictions apply to real weights through their degree-one and degree-two unit-box coordinates.

The replay command is

\[
\texttt{node verify\_five\_active\_predecessors.mjs}.
\]

The initial semantic replay used the isolated JavaScript runtime while the native workspace was offline. The receipt records the exact inputs, output and independent coefficient comparison. Kernel formalization remains pending.
