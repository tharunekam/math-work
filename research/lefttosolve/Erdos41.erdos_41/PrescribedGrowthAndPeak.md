# Exact upper density together with a prescribed lower growth exponent

Let h≥2 and C=h²−h+1. For any finite ordinary B_h prefix F, any 0<c≤C^(−1/h) and any 0<γ≤1/C, there is an infinite ordinary B_h extension A with
```
limsup A(X)/X^(1/h)=c,      liminf A(X)/X^(1/h)=0,
liminf log A(X)/log X=γ,    limsup log A(X)/log X=1/h.
```
In addition, if c<C^(−1/h) or γ<1/C, the same construction has A(X)≥k X^γ for every sufficiently large X, for some constant k>0. At the joint endpoint γ=1/C and c=C^(−1/h), it gives A(X)≥X^γ/(log X)^O_h(1). The old prefix can be arbitrary. At h=3 this combines the upper endpoint 7^(−1/3) with positive lower logarithmic exponent 1/7 on the same row. The separate two-field construction at commit 13cee6f944b3f2837f7e13a0054e6fa3ff66e56e achieves a larger lower exponent at a different upper endpoint.

## Rotate the high coordinates to control every prefix

Use the notation and the finite mixed B_h proof of AllOrderProjectiveRadixExtension.md, including the unit dilation that makes the q projective high labels equidistributed. An additional **common translation** of the full logarithms modulo V preserves both their full h-sum uniqueness and the (h−1)-sum uniqueness of the high residues modulo R. In both comparisons the counts are equal. Recompute both digits after the translation. Choose the translation so that for every 0≤j≤R there are at least jq/R high labels in the half-open interval [0,j). Indeed on the cyclic list of R indicators subtract the constant q/R at each site, take a location where a partial sum is minimal, and start immediately after that prefix. Every subsequent wrapped partial sum is nonnegative. The macro-scale equidistribution is retained since translation only multiplies Fourier coefficients by unit phases. One high label may now be zero. Its vertex is still at least T>M and its contribution to all initial normalized counts is negligible. The small-interval upper estimate from the preceding note applies unchanged.

We may also add any common nonnegative multiple of B to the encoded fresh vertices, translating all high digits as ordinary integers. The mixed proof still applies to these shifted digits: when r=s both high sums gain the same translation, and when r≠s the old low-coordinate and divisibility arguments are unchanged. For (h,0) every fresh vertex still exceeds the old maximum.

## Stage parameters

Use stage endpoints E containing all preceding vertices; after the initial finite stages the old count n is asymptotic to c E^(1/h). Set M=E in the integer encoding. If c<C^(−1/h), fix a large K such that c^h(C+h²/K)<1 and take a prime q∈[KE,2KE]. If c=C^(−1/h) take a prime q∈[E log E,2E log E]. Bertrand's postulate suffices. The radix is exactly B=Cq+h²E+h, and the modulus is R=(q^h−1)/(q−1). Put L=BR. Then q~E up to constants in the first case and q~E log E in the second. The maximal fresh block height before the extra delay is at most L. In both cases log L/log E→h.

First consider γ=1/C. Use the unrounded new starting threshold D_0=nL/q; this has order n q^(h−1). If γ<1/C instead take D_0=n^(1/γ) when n^(1/γ)=o(L), and read the scale adaptation below when the requested γ is smaller yet. In all cases of this first construction impose D=B ceil(D_0/B), and add D to every fresh site. At the actual start the ratio A(D)/D^γ is determined by the n old sites.

For complete precision across the whole range of γ, the stage size adapts as follows. When 0<γ≤1/h², choose a constant κ>1/(h²γ) and **less** than (1/(hγ)−1/h)/(h−1); the interval is nonempty exactly when γ<1/h, which holds. Now take q∈[E^κ,2E^κ] instead of the preceding choices. Then c<C^(−1/h) is obtained by thinning, and c=C^(−1/h) is obtained at full asymptotic density. In this range set D_0=n^(1/γ). With these assignments for all γ, the following conditions hold:
```
B=o(D_0),   D_0=o(L),   nL/q=O(D_0),   D= D_0(1+o(1)).
```
For 1/h²<γ<1/C these comparisons follow from q=E^(1+o(1)), n=E^(1/h+o(1)), and h−1+1/h<1/(hγ)<h. For the low range they follow from hκ>1/(hγ)>1/h+(h−1)κ; choose κ>1 if needed (the left endpoint is already ≥1 at γ≤1/h²). At γ=1/C they follow directly from D_0=nL/q and q/n→∞; for h=2 the same comparison B=o(D_0) uses n→∞.

The new endpoint is E'=D+L. Retain a fraction
```
ρ = min(1, c (E')^(1/h)/q)
```
of the fresh vertices, chosen by successive differences of floor(ρi) in increasing fresh order. Then ρ is bounded away from zero and ρq/(E')^(1/h)→c. This uses B/q=C+h²E/q+o(1), R/q^(h−1)→1 and D/L→0. In the fixed-K case the strict margin ensures the minimum eventually chooses its second argument. In the full-endpoint case the minimum may choose 1, which also gives the stated limit. The old count n=o((E')^(1/h)). This proves n'~c(E')^(1/h) stage by stage.

## All heights and the imposed bottleneck

For D<X≤E', the centered-rotation property gives a fresh count from below of
```
ρ q (X−D)/L − O(1+q/R).
```
To see this, all sites with high label p<floor((X−D)/B) already occur, since the low tag and scalar digit sum is <B. At heights X≥2D the count is therefore ≥c' q X/L once E is large. At E≤X≤2D the n old sites are present. Since n L/q=O(D), at all heights X∈[E,E'] we obtain
```
A(X)/X^γ ≥ c'' n/D^γ .
```
In fact over X≥2D, the lower bound (q/L) X^(1−γ) increases; at 2D it is ≥c'' n/D^γ. At X=D there are exactly n old sites. For γ<1/C, D~n^(1/γ), so n/D^γ→1. For γ=1/C and a strict c, q~E and D~n q^(h−1), giving n/D^γ bounded above and below by positive constants. At the joint endpoint q~E log E one gets n/D^γ comparable to (log E)^(−(h−1)/C). These matching bottlenecks prove the exact liminf logarithmic exponent and the stated lower growth bound.

For the prescribed upper limit consider t=(X−D)/L during the fresh block; the macro-scale distribution and the local high B_(h−1) bound are the same as in AllOrderProjectiveRadixExtension.md. At t bounded away from zero they show the fresh ratio is at most (c+o(1)) t^(1−1/h), with the old mass negligible. If t→0 and X−D≥B the small-interval bound makes the fresh ratio o(1); for X−D<B at most one fresh point contributes. The old normalized ratio is ≤n/E^(1/h)=c+o(1) throughout. The preceding empty interval only lowers the ratio. At D the ratio n/D^(1/h) tends to zero because γ<1/h. The endpoints E' attain c, so the upper logarithmic exponent is exactly 1/h.