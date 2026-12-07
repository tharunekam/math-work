# Edge-reversal inequalities at a jointly minimizing counterexample

Let a finite bipartite tournament carry positive weights \(p\). Let \(\mathcal C\) be a family of missing triples meeting every alternating directed square. Write \(U_i\) for outgoing mass, \(r_i=(1-U_i)_+\), and \(M\) for total missing-triple mass. Fix \(K\ge0\) and

\[
P=3\sum_i p_ir_i^2+KM.
\]

Assume that, at these weights and this labelled bipartition, the chosen orientation and missing cover minimize \(P\) over the finite set of orientation/cover choices.

## Compatibility with minimum positive support

For the counterexample reduction with \(K\ge6\), first choose the least total positive support size \(N\) admitting a counterexample. Fix its labelled bipartition. The small-mass and clipping reductions provide a point of the compact domain

\[
[0,1]^N\cap\left\{\sum_i p_i\ge1\right\}
\]

with \(P<1\). Minimize \(P\) jointly over that domain and the finite set of admissible orientation/cover pairs. The minimum remains below one.

A zero coordinate would give a smaller-support counterexample with the same total mass, contradicting the choice of \(N\). The existing \(K\ge6\) boundary-deletion argument excludes coordinates equal to one. The small-mass inequality gives total mass greater than two. The resulting joint minimizer is continuously stationary and optimal under fixed-weight edge reversals.

This construction makes the discrete-optimality premise available at the already minimal support size. It chooses a joint minimizer before using the edge-reversal inequality.

## Two valid cover repairs

Fix an arc \(i\to j\), and let \(b_j\) be the full mass of the part opposite \(j\). Reverse the arc. Remove every missing face containing both \(i,j\).

Every newly created alternating square has the form

\[
j\to i\to u\to v\to j.
\]

It is covered by either of the following repair families.

- Add all \(\{i,j,u\}\) with \(i\to u\) and \(u\ne j\).
- Add all \(\{i,j,v\}\) with \(v\to j\) and \(v\ne i\).

The masses of the third vertices in these two families are

\[
R_1=U_i-p_j,\qquad R_2=b_j-U_j-p_i.
\]

Both are nonnegative. Every square avoiding the reversed edge retains its original missing face. Every new square contains a face from either repair family. Thus both repairs give valid covers.

Let \(M_{ij}\) be the sum of the weights of third vertices completing an old missing face with \(i,j\). The removed mass is \(p_ip_jM_{ij}\). Every repair face contains \(i,j\), and hence is disjoint from the retained family. For either repair, the exact missing-mass change is

\[
\Delta M=p_ip_j(R_k-M_{ij}).
\]

One may choose \(R=\min(R_1,R_2)\).

## The variance change

Only the two endpoint outgoing masses change. The exact change in the variance term is

\[
\Delta V=
3p_i\left((1-U_i+p_j)_+^2-r_i^2\right)
+3p_j\left((r_j-p_i)_+^2-r_j^2\right).
\]

The elementary positive-part inequalities

\[
(1-U_i+p_j)_+\le r_i+p_j,
\qquad
(r_j-p_i)_+^2\le(r_j-p_i)^2
\]

give

\[
\Delta V\le
p_ip_j\left(6(r_i-r_j)+3(p_i+p_j)\right).
\]

Discrete optimality makes the total objective change nonnegative. Combining it with this upper bound and dividing by \(p_ip_j>0\) yields

\[
\boxed{
KM_{ij}\le KR+6(r_i-r_j)+3(p_i+p_j).
}
\]

The same inequality holds with each \(R_k\) separately.

If \(i\) is strictly active, the first positive-part estimate is an equality. Keeping the second positive-part expression gives the stronger bound

\[
KM_{ij}\le
KR+6r_i+3p_j+
\frac3{p_i}\left((r_j-p_i)_+^2-r_j^2\right).
\]

## Linear cuts for coefficient eight

Suppose \(i,j\) are strictly active, so \(U_i=1-r_i\) and \(U_j=1-r_j\). Let \(m_{ij}\ge0\) be any known lower bound for \(M_{ij}\). For \(K=8\), the two repairs give

\[
8m_{ij}\le
8-2r_i-6r_j+3p_i-5p_j
\]

and

\[
8m_{ij}\le
8b_j-8+6r_i+2r_j-5p_i+3p_j.
\]

Selected missing active faces provide a linear expression for \(m_{ij}\). These are additional necessary inequalities for the five-active cases after making the joint-minimum choice.

## Verification scope

The standalone exact JavaScript diagnostic verifies both repaired covers after each tested edge reversal, the exact missing-mass changes, and the scalar variance upper bound. It uses integer weights and integer thresholds, so all checked arithmetic is exact. The initial run used the isolated JavaScript runtime while the native workspace was offline. The receipt records that execution and includes a Node replay command.

The five-active nonlinear exclusion remains open.
