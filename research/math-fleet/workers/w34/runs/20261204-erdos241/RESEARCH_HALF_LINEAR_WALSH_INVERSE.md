# An inverse theorem below the half-linear hole bound

Let A be a B3 set of odd size m≥5 in a finite abelian group G of even
order. Let H=G∖(A+A−A), h=|H|, V=G/2G and v=|V|. Write N_r and H_r for
the counts of labels and holes over r∈V. The quotient has order a power
of two with v≥2. All transforms on V below are unnormalized. This note
uses the order-two ledger in RESEARCH_TWO_PRIMARY_HOLE_EQUIDISTRIBUTION.md.

Assume h<(m−3)/2. There is a unique odd k≥3 such that

    k²−k+3 < m < k²+k+3.                                              (1)

There are integers a,b, a sign δ∈{−1,1}, and a residue r₀∈V such that

    N_r = a + δ k 1_{r=r₀},
    H_r = b + δ s k 1_{r=r₀},     s=(m−2−k²)/2.                       (2)

In particular v divides m−δk and h−δsk. For v=2 the choice of which
residue is regarded as exceptional need not be unique. The common k is
unique. When s=0 the holes have the same count in every coset.

## The simultaneous Walsh restriction

For a nonprincipal character of V let u be its transform of N and w its
transform of H. Its lift is an order-two character of G, so

    u(u²−m+2)=−2w,      |w|≤h,      u≡m (mod 2).                      (3)

The positive odd k=|u| therefore satisfies k·|k²−m+2|<m−3. At k=1
there is equality, so k≥3. The two strict inequalities equivalent to
this last bound are

    k³+2k+3 < (k+1)m,     (k−1)m < k³+2k−3.

Division by k+1 and k−1 yields (1). The intervals (1) for consecutive
odd k≥3 are disjoint. Every nonprincipal Walsh transform of N thus
equals ±k for the same k, and (3) gives w=su simultaneously. Inverting
the transforms, including the principal terms m and h, gives

    H_r = s N_r + (h−s m)/v.                                          (4)

## Why only one residue is exceptional

Write the Walsh coefficients as εχk for nonprincipal χ, where εχ=±1.
Walsh inversion at two residues r,r' gives

    v(N_r−N_{r'}) = k Σ_{χ≠1} εχ (χ(r)−χ(r')).

Since k is odd and v is a power of two, k divides every difference of
the N_r. For distinct r,r', exactly v/2 Walsh characters take different
values at these two points. Thus the absolute value of the sum on the
right after removing k is at most v, and |N_r−N_{r'}|≤k. The counts
cannot all coincide because their nonprincipal transforms are nonzero.
They therefore take precisely two values a₀ and a₀+k. Let P be the
nonempty proper subset taking the higher value. For every nonprincipal
character the transform of 1_P is ±1. With its principal transform |P|,
finite Parseval gives

    |P|v = |P|² + v−1,    (|P|−1)(|P|−(v−1))=0.

Taking r₀ to be the unique point of P or of its complement yields the
first identity in (2). Equation (4) gives the second. The coprimality
of k and v is essential to the two-level step.

## How often the scalar obstruction is linear

Let L(m)=min_{1≤k≤m, k odd} k|k²−m+2|/2, so h≥L(m). Outside the open
intervals (1) the minimum is exactly (m−3)/2. Inside (1), its k gives
a strictly smaller value while all other k give at least (m−3)/2.
This identifies the previously sufficient closed intervals from the
order-two note as the precise complementary family for odd m≥5.

More generally, fix 0<γ<1/2. The odd cardinalities for which L(m)≥γm
have relative natural density 1−γ among odd m. To see this, k=1 gives
L's test value (m−3)/2≥γm for all sufficiently large m. For k≥3 the
test value is below γm exactly when

    (k³+2k)/(k+2γ) < m < (k³+2k)/(k−2γ).

This interval is centered at k²+O_γ(1) and has length
4γk+O_γ(1/k). For consecutive large odd k the center separation is
4k+O(1), so the intervals are eventually disjoint. The number of odd
integers in each interval differs from half its length by O(1).
Summing these counts over odd k≤√X, with O(√X) boundary error for
the final partial interval, gives γX/2+O_γ(√X+log X). The ambient
odd cardinalities number X/2+O(1). This distribution concerns the
explicit arithmetic lower bound, independently of existence or
optimality of any particular B3 set.

The assertions are finite-group implications. They give no numerical
improvement for the unresolved interval asymptotic in Erdős 241.
