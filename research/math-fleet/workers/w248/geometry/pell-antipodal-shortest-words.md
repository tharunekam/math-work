# Exact marked lengths on a Pell family of parabolic antipodes

For odd j≥5 write (1+√2)^j=a+b√2, set m=2b, n=2m. For the three nilpotents N_A,N_B,N_C of the previous paper let D_A,D_B,D_C be the genuine signed word lengths of I+mN_L in G_n, using T,T⁻¹,S,S⁻¹. Both signs of each vertex have the same lengths here. The family includes n=116,676,3940,22964,133844,780100,4546756 and 26500436.

**Infinite dichotomy.** Put α=((3+√13)/2)^(1/4). The minimum d=D_B=D_C satisfies
2j log(1+√2)/log α ≤ d ≤ 6j.
Either D_A=d, or (D_A,D_B,D_C)=(6j+2,6j,6j). In the latter case every shortest projective spelling of the B and C vertices is one of the six distinct cyclic shifts of (t² s t⁻² s)^j. Two spell B and four spell C. For each prescribed signed lift the spelling counts are respectively 2^(2j) and 2^(2j+1). In either alternative the antipodes ±T^m have all four neighbors strictly closer.

Indeed P=[[2,1],[1,0]]=I+H, H=[[1,1],[1,−1]], H²=2I. Then P^j=aI+bH and C=P²=T²ST⁻²S⁻¹=[[5,2],[2,1]]. Using a²−2b²=−1 and odd a, one gets C^j≡−I+mN_C modulo 2m. Its length is at most 6j<m. Rotation signs give either signed lift, so the even-base orbit theorem applies.

For the lower bound choose an orbit-minimal cyclic mixed word. The trace of any integral lift is ±(2−m² det Y), with det Y even. A parabolic integral lift is projectively conjugate in PSL₂(Z) to t^k, with m dividing k. To see divisibility, the integer span of the entries of W−I is invariant under integral conjugation and is |k| for that parabolic normal form. The cyclically reduced free-product word of t^k in PSL₂(Z)=C₂*C₃ has |k| order-three syllables. Each marked translation spelling contributes at most one such syllable per letter, even after cyclic reduction. Hence a nontrivial parabolic lift would have length ≥m>6j. A scalar lift is also impossible. Thus |tr W|≥2m²−2. The larger eigenvalue in absolute value is ≥(1+√2)^(2j), since this equals the exact positive larger eigenvalue of C^j and its trace is 2m²−2. For a cyclically mixed length-d word the rotations separate the k translation letters in each run, and ||T^k||≤α^(k+1); multiply over runs to bound its spectral radius by α^d. This proves the lower inequality.

If D_A>d, the three-line theorem forces every orbit minimizer to have even translation runs with alternating signs. The sharper bound (1+√2)^(d/3) from that language gives d≥6j and therefore exact equality. Equality also forces every run to have length two. The cyclic word is thus one of exactly six strings, as changing its sign orientation simply shifts by three positions. At C there are four cyclic positions per period and at B two. Each word has 2j rotations; any signed choice of each rotation flips the resulting lift according to the parity of the sign toggles. Hence exactly 2^(2j−1) such choices give each sign. The general antipode maximum follows separately from the cyclic-braid argument.

**Finite exact values.** For odd j≤19 the unrestricted lower bound already forces d=6j by even parity, since 0<6−2log(1+√2)/log α<0.099. We can resolve D_A by enumerating integral matrices at the proposed shorter length, without enumerating the whole group. If D_A=6j, its geodesic is an orbit-minimal cyclic word, so |tr W|≤α^(6j)+α^(−6j). Any linear rotation of the spelling still has operator norm ≤α^(6j+1): there can be at most one more translation run than intervening rotations. Use a rational upper bound α<13481/10000, proved by substituting in x^8−3x^4−1. Define H=ceil((13481/10000)^(6j+1)). Across these eight j the trace bound is <4m²−2. Since the relative nilpotent has even determinant, the only possible hyperbolic traces of the lift normalized by its sign are 2+e m² for e=±2. Enumerate

    a₀=1+2m x,   d₀=1+2m y,   y=e m/2−x,
    b₀=m l,      c₀=2m u,     l u=e/2+e m x−2x².

Impose all four absolute entry bounds H. Inversion swaps a₀,d₀ and negates the off-diagonals; conjugation by diag(1,−1) changes both off-diagonal signs and preserves the metric and the target. We may therefore restrict x≤y and l positive. Every remaining admissible l is an odd positive divisor of the displayed integer; checking them supplies a complete finite search. For each integral matrix calculate the genuine projective distance by peeling powers of R=[[1,1],[0,1]] or L=[[1,0],[1,1]] from its nonnegative form, and retaining the two costs for W and Ws. For a block R^k these costs become (x+k,x+k+1); for L^k they become (y+k+1,y+k). Include both possible left and right powers of s and both total signs. The implementation cross-checks this evaluation on the complete integral ball through radius 17 (21,886 representatives), and all three smallest Pell results against the distinct exact finite-group midpoint algorithm.

The quadratic-sieve replay improves performance without changing the integral search. For odd p, the roots x of e/2+e m x−2x² modulo p are given by (2x−e m/2)²=m²+e mod p. It sieves those two roots (one for a ramified prime) through each interval, divides out all associated p-powers, and enumerates every divisor using the residual prime if present. The determinant product itself is never formed in floating point; the coordinate products used by the positive continued fraction stay below their exact integer bounds. Matrix entries and all intermediate integer arithmetic involving them are verified to stay in the exact JavaScript integer range for these j. The pilot direct trial-division census and the independent modular sieve match all integer counts through j=13.

The reported finite counts are for the normalized integral lifts bounded by H and admitted traces only. Their least length gives the desired exclusion at 6j; a longer length in this list is not asserted to enumerate every geodesic of that longer length. The orbit argument gives an actual length 6j+2 after the shorter possibility is excluded. This theorem concerns the named vertices in the original Cayley metric, and leaves global adjacent sphere comparisons open.

The eight completed exact enumerations are as follows.

| j | Original modulus | A distance | B and C distance | Normalized lifts examined |
|---:|---:|---:|---:|---:|
|5|116|32|30|135|
|7|676|44|42|758|
|9|3940|56|54|4129|
|11|22964|68|66|23029|
|13|133844|80|78|147401|
|15|780100|92|90|935461|
|17|4546756|104|102|7582005|
|19|26500436|116|114|51923115|

The last row tested 49,241,072 integer diagonal positions and enumerated 773,825,855 divisors. The smaller three cases also match the finite marked-ball midpoint census exactly.
