# Exact crossing distributions from binary reset blocks

Fix coprime integers 0<a<d and write b=d−a. Give (P,N) the ordered score
(aP+bN,P−N) and always choose the lexicographic minimum. For a binary
word read from most to least significant bit, U,V are the optimal count
pairs for the current integer and its successor. Put M=min(U+(1,0),
V+(0,1)). Reading 0 gives (U,M) and reading 1 gives (M,V). Initially
U=(0,0), V=(1,0). Translation by a common pair preserves the order.
These definitions match the verified Price.lexState.

## The two resets

When M comes from U, bit 0 resets the relative pair to A=((0,0),(1,0))
after subtracting its new first endpoint. When M comes from V, bit 1
resets the relative pair to B=((0,0),(0,−1)). The other bit continues.
There is exactly one reset and one continuation at every vertex. The
choice of these two symbols therefore encodes the binary input word
bijectively, including trailing zeros and words of length zero.

Write e=0 at A and e=1 at B. An immediate reset has no cost and preserves
its endpoint. For k≥1 consecutive continuations from a reset, put
p(k)=ceil(bk/d). The two successive count pairs, measured from the old
first endpoint, are

    U=(p(k)−e,0),       V=(1−e,k−p(k)).

For k=1 the first continuation is 1 at A and 0 at B. Both formulas follow
since p(1)=1. At k≥1 the difference of scalar costs of V+(0,1) and
U+(1,0) is b(k+1)−d p(k). If the difference vanishes the second candidate
has slope lower by k+1. Thus M comes from U exactly when p(k+1)=p(k)+1.
In that case continuation adds a positive to U and leaves V fixed. In
the other case continuation leaves U fixed and adds a negative to V.
This proves the formula by induction, including every rational tie.

After k≥1 continuations and then a reset, the length j=k+1 block ends
in A if p(k+1)=p(k)+1 and in B otherwise. Add the old indicator e to the
positive count and subtract the new indicator to express the increment
in coordinates that agree at shared endpoints. Each A-ending block has
increment (p(k),0). Each B-ending block has increment (0,j−p(k)).
Both increments are independent of the old endpoint.

Each i≥1 occurs in exactly one A-ending block with p(k)=i. Its length is
j=1+floor(di/b), since j is the first time p(j)>i. Each n≥1 occurs in
exactly one B-ending block with j−p(j)=n. Its length is j=ceil(dn/a),
the first time floor(aj/d) reaches n. Immediate resets at k=0 are counted
separately and have length one.

## The generating function

Use z for width, x for positives and y for negatives. The following formal
series in z have polynomial coefficients. Define

    A=Σ_{i≥1}x^i z^(1+floor(di/b)),
    B=Σ_{n≥1}y^n z^ceil(dn/a),
    T=Σ_{k≥1}x^p(k) z^k,       H=z+A+B.

Let F_s count all continuations from endpoint s, including the factor
x^e for its endpoint gauge. Finishing without another bit contributes
1 at A and x at B. Finishing with k≥1 continuations and no subsequent
reset contributes T at either endpoint. The first reset decomposition is

    F_A=1+T+zF_A+A F_A+B F_B,
    F_B=x+T+zF_B+A F_A+B F_B.

Hence F_B−F_A=(x−1)/(1−z). For each p≥1 the lengths k with p(k)=p
run from floor(d(p−1)/b)+1 through floor(dp/b), so
(1−z)T=xz+(x−1)A. Substitution gives the full first-endpoint sign
distribution, including the zero word, as

    F_A=(1−x)/(1−z) + x / ((1−z)(1−H)).

All divisions here have unit constant term. If m≥2, a crossing contribution
has sign counts (m+bk,m−ak) for an integer k≥1 with ak≤m. The correction
(1−x)/(1−z) has no coefficient there. It suffices to compute D=1/((1−z)
(1−H)) at shifted pairs (p,n)=(m+bk−1,m−ak).

## Removing the width dimension

For fixed p,n set u=floor(dp/b), v=floor(dn/a), and keep the coefficients
of z^(u+v+r) with r≥0. Every summand in D=1/(1−z)+HD has nonnegative
excess r. This follows inductively from the following shifts. An earlier
entry (p',n), p'<p, contributes by a positive token i=p−p'. Its shift
in r is

    1+floor(d(p−p')/b)+floor(dp'/b)−floor(dp/b).

This is one when the residue of dp' modulo b is at most that of dp, and
zero otherwise. For (p,n'), n'<n, the negative token has excess shift

    ceil(d(n−n')/a)+floor(dn'/a)−floor(dn/a).

This is one when the residue of dn' modulo a is strictly smaller than
that of dn, and zero otherwise. Equality belongs to the zero case.
The zero token z adds one further unit of excess at the same (p,n).
Only the origin has an inhomogeneous term, with every coefficient one.
Consequently each new excess polynomial is obtained by these two residue
prefix sums, followed by multiplication by 1/(1−z), truncated at the
largest requested excess. A target (p,n) only uses its lower-left
rectangle. The union of these rectangles suffices.

The implementation stores each coefficient as a fixed-width field in a
single nonnegative integer. A coefficient of D at width l is at most
2^l+1 by the full distribution identity above. A residue aggregate sums
at most P_max+N_max+2 such values. A field size L+bitlength(P_max+N_max+3)
+4 therefore prevents carries at every used field. At each cell the
excess is clipped by L−u−v before insertion into the residue trees.
The truncated prefix convolution uses doubling shifts of 1, 2, 4, … fields.

The control builds the full original two-endpoint lexicographic distribution
and compares every coefficient at every width 0..18 for every reduced price
of denominator at most 18. All 1,919 complete distribution comparisons
matched. The separate 868 selected budget/width cells also matched the
previous exact counts, each summed over every admissible rational price.
The audit and source hashes are in ../joins/crossing-block-series-audit.json.
The numerical audit used Python. Its running time does not measure a Lean
kernel replay of the block formula.
