# Quantitative same-part merging at minimum positive support

Let a positively weighted finite bipartite tournament have outgoing masses \(U_v\), residuals \(r_v=(1-U_v)_+\), and a missing-triple family \(\mathcal C\) covering every alternating directed square. Fix \(K\ge0\) and

\[
P=3\sum_vp_vr_v^2+KM.
\]

Assume the weights are stationary in the positive orthant, \(P<1\), and the total mass is at least one. Assume also that every valid smaller-support configuration with this same total mass has objective at least one. This is the minimum-positive-support premise used for the block counterexample.

Write \(\delta=1-P>0\). Missing marginals are denoted by \(M_i\), and \(M_{ij}\) is the total weight of third vertices completing a missing face with \(i,j\).

## Merging one same-part vertex into another

Fix distinct same-part vertices \(i,j\). Delete \(j\) and increase the weight of \(i\) from \(p_i\) to \(p_i+p_j\). Keep the induced orientation and induced missing cover on the remaining vertices. Every remaining directed square retains its original covering face, so this is a valid smaller-support configuration. Total mass is preserved.

The enlarged weight \(p_i+p_j\) is allowed by the smaller-support premise. That premise ranges over the original weighted problem.

Let \(P_{j\to i}\) denote its objective. Minimum support gives

\[
P_{j\to i}-P\ge\delta.
\tag{1}
\]

For an opposite-part vertex \(v\), its residual argument changes by

\[
h_v=p_j\left(\mathbf1_{v\to j}-\mathbf1_{v\to i}\right).
\]

The residuals at \(i,j\) themselves remain fixed.

## Exact missing-mass change

Split the old missing mass into faces avoiding \(i,j\), faces containing only \(i\), faces containing only \(j\), and faces containing both. Expansion gives

\[
\boxed{
M_{j\to i}-M
=p_j(M_i-M_j)-p_j^2M_{ij}.
}
\tag{2}
\]

This identity includes every old missing face.

## The residual-square remainder

For real \(x,h\),

\[
(x+h)_+^2-x_+^2-2x_+h\le h^2.
\tag{3}
\]

One proof separates \(x\ge0\) from \(x\le0\). In the first case, clipping can only decrease \((x+h)^2\). In the second, \((x+h)_+\le h_+\le |h|\).

If \(x\le0\) and \(h\le0\), the left side of (3) is exactly zero. Therefore an inactive opposite-part vertex contributes only when \(v\to j\) and \(i\to v\).

Let \(D_{ij}^S\) be the strictly active mass of opposite-part vertices distinguishing \(i,j\). Let

\[
L_{j\to i}
=\sum_{\substack{v\to j,\ i\to v\\U_v\ge1}}p_v.
\]

The quadratic residual remainder is at most

\[
3p_j^2(D_{ij}^S+L_{j\to i}).
\]

Stationarity gives

\[
3r_i^2-6\sum_{v\to i}p_vr_v+KM_i=0
\]

and the corresponding equation at \(j\). Thus the linear residual change cancels the linear term in (2). Consequently

\[
P_{j\to i}-P
\le
p_j^2\left(3(D_{ij}^S+L_{j\to i})-KM_{ij}\right).
\]

Combining with (1) proves

\[
\boxed{
\delta\le
p_j^2\left(3(D_{ij}^S+L_{j\to i})-KM_{ij}\right).
}
\tag{4}
\]

The reverse merger gives the same formula with \(i,j\) exchanged.

## Quantitative half-Gram pair bound

Let \(D_{ij}\) be the full distinguishing mass. The two inactive loss sets partition its inactive contribution,

\[
L_{j\to i}+L_{i\to j}=D_{ij}-D_{ij}^S.
\]

Divide the two inequalities (4) by their positive squared weights and add. This gives

\[
\boxed{
\delta\left(\frac1{p_i^2}+\frac1{p_j^2}\right)
\le3(D_{ij}+D_{ij}^S)-2KM_{ij}.
}
\tag{5}
\]

Equivalently, its division-free form is

\[
\boxed{
\delta(p_i^2+p_j^2)
\le
p_i^2p_j^2\left(3(D_{ij}+D_{ij}^S)-2KM_{ij}\right).
}
\tag{6}
\]

The right side of (5) is six times the pair-direction quadratic form of the half-weight Gram matrix. This supplies a positive quantitative lower bound under the minimum-support premise.

## Bounds using active data

Suppose \(i,j\) are strictly active. Let \(b\) be the full opposite-part mass. Let \(U_i^S,U_j^S\) be their active outgoing masses, and let \(c_{\mathrm{out}},c_{\mathrm{in}}\) be their active common outgoing and incoming masses. Define

\[
c_0=\max(0,c_{\mathrm{out}},U_i+U_j-b+c_{\mathrm{in}}).
\]

The full common outgoing mass is at least \(c_0\). Hence

\[
D_{ij}^S+L_{j\to i}
\le U_i-c_0+U_j^S-c_{\mathrm{out}}.
\]

Every lower bound \(0\le m_{ij}\le M_{ij}\) therefore yields

\[
\boxed{
\delta\le p_j^2
\left(3(U_i-c_0+U_j^S-c_{\mathrm{out}})-Km_{ij}\right).
}
\tag{7}
\]

Exchange \(i,j\) for the reverse inequality. Increasing \(b\) weakens these bounds, so the full-part upper bounds used by the ten-variable relaxation remain applicable.

## An antichain consequence

Suppose two same-part vertices have identical outgoing patterns on the strictly active opposite vertices. Then \(D_{ij}^S=0\). If their full outgoing sets satisfy \(N^+(i)\subseteq N^+(j)\), the loss set for the merger \(j\to i\) is empty. Formula (4) would give

\[
0<\delta\le-Kp_j^2M_{ij}\le0.
\]

Thus vertices with a common active outgoing pattern have pairwise incomparable full outgoing neighbourhoods. This applies to arbitrary finite support.

## Exact diagnostic and scope

The standalone diagnostic checks the exact merged missing-mass identity and the objective bound with the linear gradient difference retained. Consequently its exact integer examples require no stationarity assumption. It tests both merger directions and the combined division-free bound.

The initial execution checked 512 integer instances using BigInt objectives and final inequalities, including 322 instances with residual walls. It used the isolated JavaScript runtime while the native workspace was offline. The accompanying receipt supplies source provenance, output and a Node replay command.

The scalar positive-part inequality (3), polynomial identity (2), stationary cancellation and positive-denominator combination isolate the ingredients for a Lean formalization. The five-active nonlinear exclusion remains open.
