# Four receiving-both active-face families excluded by exact quadratic certificates

Assume the support-minimal stationary counterexample to the bipartite square-cover inequality with coefficient \(K=8\), as in REDUCTION.md and EDGE_REVERSAL.md. Suppose its five strictly active vertices have the receiving-both orientation

\[
a\to b\to c\to d\to a,\qquad a\to e,\qquad c\to e.
\]

The active weights are \(A,C,B,D,E\), with residuals \(\alpha,\gamma,\beta,\delta,\varepsilon\). All ten coordinates belong to \([0,1]\). Every vertex receives from a strictly active vertex. Let

\[
Z=A\alpha+C\gamma+B\beta+D\delta+E\varepsilon.
\]

Euler stationarity gives the objective \(P=2Z<1\). The positive violation gap is \(1-2Z\). The full part masses exceed one.

## The excluded families

Index the six eligible active missing faces by

\[
(acb,\ acd,\ abd,\ cbd,\ ade,\ cbe)
\]

using bit values \(1,2,4,8,16,32\). The core directed square requires at least one of the first four faces. The complete active missing family therefore has sixty possible masks.

**Every complete active family containing all four core faces is excluded.** The four masks are

\[
15,\quad31,\quad47,\quad63.
\]

In addition, when the complete family is mask \(12=\{abd,cbd\}\), three order subcells are excluded. The first maximum is taken among \(A,D,E\), and the second among \(C,B,E\). The excluded maximum pairs are

\[
(E,C),\qquad(A,E),\qquad(A,C).
\]

The inequalities defining a maximum are weak, so ties are covered.

The proof uses thirty exact integer combinations of quadratic inequalities. Twenty-seven charts cover every pair of maximum choices for masks \(15,31,63\). The simultaneous swap \(a\leftrightarrow c,\ b\leftrightarrow d\) preserves the active orientation and transports mask \(31\) to mask \(47\). The remaining three charts give the stated partial result for mask \(12\).

## The semantic polynomial rows

The standalone verifier reconstructs each polynomial directly from its mathematical expression. Write \(p=(A,C,B,D,E)\), \(r=(\alpha,\gamma,\beta,\delta,\varepsilon)\), and \(U_i=1-r_i\). The outgoing active masses in this order are

\[
U_i^S=(B+E,D+E,C,A,0),
\]

and the active incoming residual masses are

\[
I_i=(D\delta,B\beta,A\alpha,C\gamma,A\alpha+C\gamma).
\]

Let

\[
q=1-\alpha-\gamma-E,\quad
a_{\max}=3-\beta-\delta-\varepsilon,\quad b_{\max}=1+q.
\]

Domination gives these full-part upper bounds. The active part masses are \(h_A=A+C,\ h_B=B+D+E\). The inactive upper bounds are \(a_{\max}-h_A,\ b_{\max}-h_B\).

The following inequalities supply the rows used by the certificates.

1. The ten coordinates lie in \([0,1]\). The full-part upper bounds exceed one, and their inactive upper bounds are nonnegative.
2. The active outgoing excess \(U_i-U_i^S\) lies between zero and the corresponding opposite inactive upper bound.
3. The first moment gives \(Z-1+q(a_{\max}-1)\ge0\).
4. The reconstructed witness bound gives \(q-E\ge0\). Indeed \(E(1-\varepsilon)\le qw\le q(1-\varepsilon)\), and \(\varepsilon<1\).
5. For each \(i\), let \(m_i\) be the sum of products of the other two weights over missing active faces through \(i\). Stationarity gives \(6I_i-3r_i^2-8m_i\ge0\).
6. The single-vertex deletion bound in ACTIVE_FRONTIER.md gives \(1-2Z\le3p_i^2(b_i-1+r_i)\), where \(b_i\) is the full opposite-part mass. Since \(b_i\le2\) for \(i=a,c\) and \(b_i\le3\) for \(i=b,d,e\), this implies \(6p_i^2+2Z-1\ge0\) and \(9p_i^2+2Z-1\ge0\), respectively.
7. For same-part \(i,j\), let \(c_{\mathrm{out}}\) and \(c_{\mathrm{in}}\) be the active common outgoing and incoming masses. Each of
   \[
   c_{\mathrm{out}},\qquad U_i+U_j-b_{\max,i}+c_{\mathrm{in}}
   \]
   is a lower bound \(c_0\) on their full common outgoing mass. Here \(b_{\max,i}\) is the appropriate opposite-part upper bound. Let \(m_{ij}\) be the sum of third weights in missing active faces containing \(i,j\). SAME_PART_MERGING.md gives
   \[
   3(U_i-c_0+U_j^S-c_{\mathrm{out}})-8m_{ij}\ge0
   \]
   and the reverse directed merger gives the exchanged inequality.
8. If \(ade\) is present as an ordinary face, every witness in \(W\) forces a missing face of marginal weight at least \(\min(AD,AE,DE)\). If \(cbe\) is present, the second square forces \(\min(CB,CE,BE)\). Their sum \(g\) satisfies \(8g\le6E\varepsilon\), as proved in MIXED_SQUARES_RECONSTRUCTED.md. Choosing the largest weight in each triple fixes its minimum pair product. When all selected products contain the positive factor \(E\), the verifier uses the equivalent cancelled inequality.
9. Each maximum choice contributes the two linear order inequalities comparing the selected largest weight with the other two.

Every used product row multiplies a nonnegative linear inequality by one coordinate \(x_i\) or its complement \(1-x_i\). The remaining quadratic rows are the nonnegative squares

\[
(4x_i-k)^2,\qquad(x_i-x_j)^2.
\]

The exact certificate files record the labels and nonnegative multipliers of every used row.

## Integer box contradiction

Use the ten degree-one monomials followed by all fifty-five degree-two monomials \(x_ix_j\), with \(i\le j\). Every real configuration yields a vector \(z\in[0,1]^{65}\).

Each semantic polynomial \(F(x)\ge0\) has the representation

\[
\sum_{j=1}^{65}a_jz_j\le b
\]

with integer coefficients. The verifier reconstructs \(b\) and all \(a_j\) by exact interpolation. It evaluates \(F\) at the origin, each \(e_i\), each \(2e_i\), and each \(e_i+e_j\). All evaluations and reconstructed coefficients are exact integers.

For nonnegative integer multipliers \(w_k\), let

\[
c_j=\sum_k w_k a_{kj},\qquad B=\sum_k w_kb_k.
\]

The combined rows imply \(\sum_jc_jz_j\le B\). The unit box gives

\[
\sum_jc_jz_j\ge\sum_j\min(0,c_j).
\]

Every chart in the packet has the strict integer contradiction

\[
\sum_j\min(0,c_j)>B.
\]

The smallest strict gap is \(6{,}396{,}302\). The integer comparison applies directly to all real weights because the lifted coordinates lie in the real unit box.

## Independent replay and scope

The discovery program generated symbolic coefficient arrays and obtained candidate multipliers through a floating-point linear program. The proof uses the saved nonnegative integer multipliers only. The solver-free verifier has a separately written semantic polynomial evaluator and a separate exact interpolation routine. The semantic coefficients agreed with all 69,762 discovery-array entries used by the thirty charts.

The standalone verification reads the adjacent certificate JSON and runs

\[
\texttt{node verify\_five\_active\_moment.mjs}.
\]

The initial replay evaluated the exact semantic verifier in the isolated JavaScript runtime while the native workspace was offline. It reconstructed 1,057 selected polynomial rows and used BigInt for every weighted combination and strict gap. The accompanying receipt records that execution and its full result.

This packet proves the stated four complete-family exclusions and three additional order subcells under the support-minimal stationary premises. The remaining receiving-both families, the duplicate-neighbourhood active pattern and the unrestricted square-cover theorem remain open. Kernel formalization of these numerical charts is pending.
