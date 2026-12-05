# A dimension-zero exceptional set for pair-sum densities around vertices

Let `a_1<a_2<…` be any infinite sequence of nonnegative integers with the B₃ property, including repetitions in the three summands. Write C_i(H) for the number of unordered pairs of vertices, allowing a repeated vertex, whose sum is within distance H of a_i. The B₂ consequence of B₃ makes this also a count of distinct pair sums. All logarithms below are natural. Set

    S_N(b) = Σ_{3≤i≤N} C_i(i^b) / i^b,     b ≥ 3/2.

This is the unnormalized harmonic sum of the physical pair-sum density around a_i multiplied by rank i. It measures pair sums near actual vertices on physical windows of radius i^b. The unrestricted infinite cubic question remains open.

## The exponent spectrum

For each fixed B₃ sequence and every 0<θ≤1,

    dim_H {b≥3/2 : limsup_N log(1+S_N(b)) / log log N ≥ θ} ≤ 1−θ.     (1)

In particular the exponents at which S_N(b)/log N has positive upper limit form a set of Hausdorff dimension zero. For Lebesgue-almost every b≥3/2, a quantitative bound valid for every ε>0 is

    S_N(b) = O_(b,ε)((1+log log N) (1+log log log N)^(1+ε)).         (2)

Both statements apply without any cubic upper bound on the vertex sequence. They control initial harmonic means. For a positive lower cubic density sequence, the exponents 3/2 and 3 actually have positive lower harmonic means. For b>3 the sum converges under the same cubic hypothesis.

## The signed-label budget

Remove the pairs that contain a_i and write the remaining count as C_i⁰(H). Every signed integer label u+v−a_i, with u≤v and a_i distinct from u,v, occurs at most once across all i and pairs. Equality of two labels gives the B₃ multiset identity {u,v,a_j}={u′,v′,a_i}. Since u and v differ from a_i, it follows that a_i=a_j; cancellation identifies the pairs. Thus

    Σ_i C_i⁰(H) ≤ 2⌊H⌋+1.                                            (3)

There are at most O(H^(1/3)) omitted pairs per i when H≥1. Indeed their labels are a single vertex in [0,H], and if m vertices lie there, their binomial(m+2,3) three-point multisets have distinct sums in [0,3H]. The implicit constant is absolute.

Fix B>3/2. For X≥1 set I_X={i≥3 : e^X≤i<e^(2X)} and S_X*(b)=Σ_{i∈I_X} C_i(i^b)/i^b. With a constant depending only on B,

    ∫_[3/2,B+2] S_X*(b) db ≤ C_B.                                    (4)

For the nondegenerate terms substitute H=i^b. The integral is at most

    (1/X) ∫_[exp(3X/2), exp(2(B+2)X)] [Σ_i C_i⁰(H)] dH/H²,

which is O_B(1) by (3). The contribution of the omitted pairs is at most an absolute constant times

    Σ_{i∈I_X} ∫_[3/2,∞) i^(−2b/3) db
      = (3/2) Σ_{i∈I_X} 1/(i log i) = O(1).

## From one block to a Hausdorff bound

On [3/2,B] use a uniform exponent mesh of width 1/X extending just beyond B. Whenever 0≤d−b≤1/X and i∈I_X, monotonicity of C_i and i^(d−b)≤e² give S_X*(b)≤e² S_X*(d). In particular, a mesh cell where the supremum exceeds Y has a right endpoint where the value exceeds e^(−2)Y. Over the next cell every value is at least e^(−2) times the value at that endpoint. The next-cell interiors are disjoint across the selected cells, so (4) bounds the number of selected cells by C_B e⁴ X/Y. The same calculation bounds the supremum on every single cell by O_B(X).

Take X=2^j. These blocks partition all sufficiently large ranks. If the limsup in (1) is at least θ, then for each 0<η<θ infinitely many blocks have S_X*(b)>X^η. Otherwise the geometric sum of the block bounds gives S_N(b)=O((log N)^η), contradicting that limsup. The exceptional set on [3/2,B] is consequently covered infinitely often by at most O_B(X^(1−η)) intervals of diameter 1/X. The sums of their d-dimensional costs over these dyadic X converge whenever d>1−η. Letting η increase to θ proves (1), followed by a countable exhaustion in B. The same single-cell bound gives S_N(b)=O_B(log N) everywhere on the compact exponent interval.

For (2), add (4) over the complete dyadic X blocks up to rank N and enlarge the last incomplete block. This gives ∫ S_N(b) db=O_B(1+log log N). Put N_j=⌈exp(exp(2^j))⌉. By Markov's inequality, the Lebesgue measure of exponents in [3/2,B] with S_(N_j)(b)>2^j j^(1+ε) is O_B(j^(−1−ε)). Borel–Cantelli and monotonicity in N now give (2) between consecutive N_j, where log log N varies by a factor asymptotic to 2. Take countably many positive ε tending to zero and countably many B.

## Two forced exponents under a cubic upper bound

Suppose a_i≤D i³. Then |A∩[0,H]|≥c_D H^(1/3) for large H. All the pairs (a_i,a_j) with a_j≤i^(3/2) contribute to C_i(i^(3/2)). Hence S_N(3/2)≥c_D log N. The same calculation gives power growth at every 0<b<3/2.

For b=3, fix a large dyadic M and partition the vertices of ranks M≤i<2M into value intervals of width M³/4. At most O_D(1) intervals meet this shell because a_(2M)≤8DM³. If their occupancies are n_l, then Σ_l n_l²≥c_D M². For each ordered pair (i,j) in the same interval and each k with a_k≤M³/4, the pair sum a_j+a_k differs from a_i by at most M³/2≤i³. There are ≥c_D M³ such triples. Removing cases j=i or k=i costs only O(M²), using |A∩[0,M³/4]|=O(M). Each remaining unordered pair sum can be counted at most twice for a given i. Thus even the nondegenerate counts satisfy

    Σ_{M≤i<2M} C_i⁰(i³)/i³ ≥ c′_D >0.

Summing the shells proves S_N(3)≥c′′_D log N. Finally if b>3, the cubic bound gives a_i+i^b≤2i^b eventually. The elementary triple count gives C_i(i^b)=O(i^(2b/3)), so S_∞(b)<∞.

## Relative density in stationary tangents

In the separate setting of a stationary physical tangent law for a cubically bounded row, put ν=(μ*μ)/2, F(y)=ν([0,y]), and let Q be the vertex rank quantile. The critical cross-energy estimate in [StationaryTangents.md](StationaryTangents.md) also gives an almost sure pathwise statement. For μ-almost every x>0,

    Σ_{k≥1} 2^k ν([x−2^(−k),x+2^(−k)]) < ∞.                          (5)

On each compact positive window for x, pair sums within a small fixed radius of x have bounded nonnegative summands, at least one of which is bounded away from zero. A finite cover by the positive annuli in that estimate gives finite near-diagonal exponent-one cross-energy between μ and ν on the window. The dyadic series in (5) is controlled by the reciprocal-distance integral, by summing a geometric progression for each pair (x,y) and using Tonelli. The finitely many remaining large radii have finite mass.

For every sufficiently short interval I that contains such x, ν(I)/|I| therefore tends to zero uniformly as its length tends to zero. Apply this at x=Q(t) for almost every t. At every such t where Q is continuous, the forward and backward increments of the pair-sum clock F∘Q are o of the corresponding increments of Q. By [StationaryRankLagIntegral.md](StationaryRankLagIntegral.md) these physical increments are themselves o(h) and ω(h^(3/2)) for rank lag h. This links the two clocks pointwise at the same typical rank. The finite exponent conclusions (1) and (2) use only the integer counting argument above.
