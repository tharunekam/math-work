# Sharp moments from a tail's cardinality and exponent sum

## Exact extremizers

Let \(x_1<\cdots<x_a\) be integer exponents with \(a\ge1\), \(e\ge1\), \(x_1\ge e\), and
\(\sum_i x_i=S\). Put
\[
 S_0=ae+\frac{a(a-1)}2,\qquad D=S-S_0=at+r,\qquad 0\le r<a.
\]
Necessarily \(D\ge0\). Define two tails:
\[
 C_{a,e,S}=\{e,e+1,\ldots,e+a-2,\ e+a-1+D\},
\]
where the initial list is empty for \(a=1\), and
\[
 B_{a,e,S}=\{\,e+i-1+t+\mathbf1_{i>a-r}:1\le i\le a\,\}.
\]
The first tail puts all excess in the last exponent. The second has consecutive exponents except for a possible single gap of two.

For every \(0\le j\le a\),
\[
 e_j(2^{-B_{a,e,S}})
 \le e_j(2^{-\{x_1,\ldots,x_a\}})
 \le e_j(2^{-C_{a,e,S}}).
\]
The same inequalities hold with \(2^x\) in place of \(2^{-x}\).
The zeroth and full-degree elementary symmetric functions agree throughout.
For every intermediate degree \(1\le j<a\), equality with an extremizer occurs only at that extremal tail.

Consequently, with any fixed low prefix \(P\subset\{1,\ldots,e-1\}\), every positive integer moment
\[
 W_d(U)=\sum_{I\subseteq U}(d)_{|I|}2^{\sum I},\qquad d\ge1,
\]
is minimized at \(P\cup B_{a,e,S}\) and maximized at \(P\cup C_{a,e,S}\).
The same is true of
\[
 A_q(U)=\sum_j\frac{e_j(2^{-U})}{q^{\underline j}},
 \qquad q\ge |P|+a.
\]
These are exact extrema for arbitrarily large exponents and arbitrary positive cardinalities. There is no adjacency or parity hypothesis.

## Proof by two-coordinate transfers

Write \(y_i=x_i-(e+i-1)\). The \(y_i\) are nonnegative nondecreasing integers with total \(D\).

For the maximum, choose the first non-last positive \(y_i\), decrease it by one, and increase \(y_a\) by one. This preserves nonnegativity and ordering. The selected two reciprocal weights have unchanged product, while their sum increases by
\[
 2^{-x_i}-2^{-(x_a+1)}>0.
\]
Their original weights also have unchanged product and an increased sum. The total excess outside the last coordinate decreases by one at each step, so this process terminates at \(C_{a,e,S}\).

For the minimum, if the largest and smallest \(y_i\) differ by at least two, choose the last minimum and first maximum. Increase the former by one and decrease the latter by one. Ordering and nonnegativity remain valid. Their actual exponent gap is at least three. The reciprocal pair sum therefore decreases by
\[
 -2^{-x_i-1}+2^{-x_j}<0,
\]
and the original pair sum decreases as well. The sum of squares of the \(y_i\) strictly decreases, so the process terminates. The final excesses are \(t\) or \(t+1\), in nondecreasing order; this is precisely \(B_{a,e,S}\).

For two selected positive weights \(u,v\), writing \(E_j\) for the elementary symmetric functions of the other weights gives
\[
 e_j=E_j+(u+v)E_{j-1}+uvE_{j-2}.
\]
Each transfer fixes \(uv\). Its effect on \(e_j\) is exactly
\(\Delta(u+v)E_{j-1}\), with a nonnegative coefficient. The coefficient is positive in every intermediate degree. This proves the simultaneous inequalities and their strictness.

Adjoining a fixed prefix convolves the tail elementary symmetric functions with the prefix's nonnegative elementary symmetric functions. All coefficients in \(W_d\) and \(A_q\) are positive. This proves the moment statements. Equivalently, at a fixed total exponent sum the complementary-subset identity writes \(W_d\) as a fixed positive multiple of \(A_{d+|U|-1}\).

## Sharp bounds with only an inequality on the sum

Suppose the unseen tail has \(a\) marks at exponents at least \(e\), but its sum is only known to be at least \(S_-\). Set
\[
 D_-=\max(0,S_- -S_0),\quad
 G=\{e,\ldots,e+a-2\},\quad L=e+a-1+D_-.
\]
The extremal normalized moment decreases as its last exponent increases. Therefore
\[
 \boxed{\quad
 A_q(P\cup F)
 \le A_q(P\cup G)+\frac{2^{-L}}q A_{q-1}(P\cup G).
 \quad}
\]
This is a sharp bound: the tail \(G\cup\{L\}\) is feasible and attains it. It is the exact insertion formula, not a Taylor estimate. When \(a=1\), \(G\) is empty. The case \(q=1\) uses \(A_0(\varnothing)=1\). With no unseen marks (\(a=0\)), the value is simply \(A_q(P)\).

If instead the tail sum is at most \(S_+\), with \(S_+\ge S_0\), then
\[
 A_q(P\cup F)\ge A_q(P\cup B_{a,e,S_+}).
\]
Indeed \(B_{a,e,S+1}\) is obtained from \(B_{a,e,S}\) by increasing exactly one coordinate by one; every normalized elementary symmetric function decreases. Thus a prescribed sum interval gives the sharp two-sided enclosure
\[
 A_q(P\cup B_{a,e,S_+})
 \le A_q(P\cup F)
 \le A_q(P\cup C_{a,e,\max(S_-,S_0)}).
\]
The minimum assertion itself concerns a fixed sum; the passage to a sum inequality uses the separate monotonicity just proved.

For unnormalized \(W_d\), monotonicity is reversed as the sum grows. Hence a lower bound on the sum gives the balanced moment as a sharp lower bound, while an upper bound on the sum gives the compressed moment as a sharp upper bound.

## Exact short evaluation

The compressed bound needs one consecutive block and one final mark. If \(m=a-1\), then
\[
 e_j((2^{-v})_{v=e}^{e+m-1})
 =2^{-j(e+m-1)+j(j-1)/2}
   {m\brack j}_2,
 \qquad
 {m\brack j}_2=
 \prod_{\ell=0}^{j-1}\frac{2^{m-\ell}-1}{2^{j-\ell}-1}.
\]
The Gaussian binomial coefficient is an integer. Equivalently, successive reciprocal coefficients satisfy
\[
 \frac{e_{j+1}}{e_j}
 =\frac{2^{m-j}-1}
 {(2^{j+1}-1)\,2^{e+m-j-1}}
 \qquad (0\le j<m).
\]
Thus arbitrarily large exponent sums enter only through \(2^{-L}\); no enumeration through all possible future heights is required. Outward integer rounding can be applied to these exact rational formulas, or the already proved geometric truncation can control omitted degrees.

## Application to the W403 prefix relation

Let the ordinary and exceptional prefix sums be \(s,t\), their remaining counts \(a,b\), and the exact exponent-sum difference be \(\delta=\sum C-\sum B\). At the next available exponent \(e\), the ordinary future must have sum at least
\[
 S_-=\delta+t+be+b(b-1)/2-s.
\]
Substitute this value directly in the boxed formula. Interchanging the sides gives the exceptional upper bound. If one side is complete, the other tail's sum is known exactly, so both sharp extrema apply.

This replaces the reciprocal-mass plus quadratic-remainder enclosure in [EvenStationarySeeds1000.md](EvenStationarySeeds1000.md) by the exact maximum of the whole normalized moment under these count and sum constraints. It is a general bounding lemma; the existing cap-1000 certificate was completed using its earlier, weaker Taylor enclosure and remains unchanged.

The cap-1000 result forces stationary cardinalities at least 1002 on both sides of every registered positive affine family. Together with the already proved moving bounds \(k\ge15,j\ge13\), full ordinary and exceptional populations are at least 1017 and 1015, respectively. These immediate full-population consequences are weaker than the prior [full-order strip and census](CardinalityStrip2001.md), which already exclude rays at every registered odd exceptional order at most 2001. The new cap theorem's substantive scope is its stationary-base bound with both moving populations unrestricted.

Neither the new extrema nor the earlier cap certificate close the unrestricted registered H1. Larger stationary bases and isolated configurations remain.

## Independent review and exact replay

The two transfer arguments and the sharp insertion formula were independently reviewed. The standard-library verifier checks:

- 98,302 tail/lower-bound pairs from every nonempty subset of exponents 1 through 16;
- 868,350 coefficient comparisons and all strictness assertions;
- 8,580 exact Gaussian-binomial coefficient formulas;
- 40,000 successive balanced-sum monotonicity steps;
- 3,586 exact insertion identities and prefix moment intervals.

A second reviewer independently reconstructed all elementary coefficients for every nonempty subset of exponents 1 through 12 and every admissible lower cutoff. That separate source passes 8,178 fixtures and 106,470 inequalities for both original and reciprocal weights. Its code and receipt are included below.

All checks passed. These finite tests corroborate the preceding general proof; they are not the source of its unbounded quantifiers.

Run:
```sh
node verify_sharp_moment_extrema.cjs
node verify_sharp_moment_extrema_independent.cjs
```

[Verifier](verify_sharp_moment_extrema.cjs) · [Exact receipt](sharp-moment-extrema-check.json) · [Independent verifier](verify_sharp_moment_extrema_independent.cjs) · [Independent receipt](sharp-moment-extrema-independent-check.json)

The original W403 target retains @kamijyojapan's credit and the moment representation retains its existing @RoaringRagnar attribution. The present result extends the reciprocal-mass transfer used in the even stationary-seed certificate. It is mathematical and exact arithmetic evidence, with no new Lean acceptance or signed filing claimed.
