# Sharp occupancy of one original prime on any arithmetic progression

Let S={F_s+F_t² : s,t≥2, F_s or F_t odd}, and A={a+hd:0≤h<L}, with arbitrary integer a and positive integer d. Put λ=log_φ L. Uniformly over all a,d,

    |A ∩ S| ≤ (4/9)λ² + O(λ+1).

The supremum over a,d attains this main term. Among even d the sharp coefficient is 2/9 for either initial parity separately. The constants are absolute, including when d grows arbitrarily fast with L. The earlier W47 maximum-prefix theorem bounds consecutive windows by their length in integers. Replacing the spatial diameter Ld by the number L of sampled points requires a different argument.

## Uniform upper estimate

For u≥1 and v≥1 the ordinary Fibonacci indices with F_s in [u,vu] form an interval of length at most log_φ v+O(1). For F_t² the bound is (1/2)log_φ v+O(1). Both follow from absolute bounds cφ^j≤F_j≤Cφ^j, j≥2. In particular either sequence has O(1) terms in any ratio-four range.

Write R=Ld. If a≤R every positive coordinate of a sum in A is below 2R. When both coordinates are at least d their index intervals have lengths M≤λ+O(1) and N≤λ/2+O(1). Exactly one out of the nine pairs of residue classes modulo three has both Fibonacci values even. Interval counts give at most (8/9)MN+O(M+N+1) eligible pairs, hence the coefficient 4/9. In a fixed parity progression exactly four residue pairs give eligible even shifts (both terms odd) and exactly four give odd shifts (just one term even). The coefficient becomes 2/9. When precisely one coordinate is ≥d, fixing it leaves the other in a span strictly shorter than d and hence at most one position of A. The contribution is O(λ+1). When both coordinates are below d the sum is in [0,2d), allowing at most two positions. This also covers negative a.

If a>R, at least one of the two coordinates belongs to [a/2,2a] and therefore has only O(1) possibilities. Once fixed, the other is in an interval [b,b+R) and a single residue class modulo d. If b≤R, the part below d contains at most one admissible value and [d,2R] contains O(λ+1) coordinates. If b>R, the ratio of endpoints is below two and there are O(1) choices. Thus the entire far case contributes only O(λ+1).

## Sharpness and the original prime menus

For the unrestricted step maximum, take d=1 and a=2. The original W47 offset multiplicity classification yields |S ∩ [2,L+1]|=(4/9)λ²+O(λ+1). For even d take d=2, a=2 or 3 and apply the single-parity prefix count through 2L+O(1), giving (2/9)λ²+O(λ+1) for each parity. See the earlier original classification and its application in ../../prime-square-exception-asymptotics.md. The present theorem concerns arbitrary spacing d and counts distinct positions with no overcount for repeated witnesses.

For any odd prime p, the positions it represents are exactly those with original offsets in (A−p)∩S. Let U(L) be the sharp maximum above, selecting the even-step version when appropriate. Suppose K of the progression positions each have m≥1 distinct genuine prime choices.

1. Their prime menus collectively contain ≥ceil(mK/U(L)) distinct primes by incidence counting. In particular, if every position is represented, the total required is ≥(9/4+o(1))L/(log_φ L)², or ≥(9/2+o(1))L/(log_φ L)² on an even step. The bound for the K represented positions is unconditional.
2. Distinct primes can be matched to at least ceil(K min(1,m/U(L))) distinct positions. In the finite incidence graph any vertex cover with a position vertices and b prime vertices must satisfy m(K−a)≤U(L)b. The stated lower bound follows from König's theorem. If m≥U(L), every position has a simultaneous distinct prime assignment.
3. If a fixed palette of P actual primes covers every term, L≤P U(L), so L≤(4/9+o(1))P(log_φ P)² as P→∞, uniformly in base and spacing. For even steps replace 4/9 by 2/9. Indeed log L≤log P+2log log L+O(1) first gives log L=O(log P), then log L≤log P+O(log log P). The coefficient is proved sharp for one-prime occupancy. The argument gives an upper bound on the length coverable by an entire prime palette.

Without a parity requirement on the two Fibonacci coordinates the same argument gives sharp unrestricted coefficient 1/2; for even steps its odd- and even-shift coefficients are 2/9 and 5/18 respectively, by the same residue counts and the unrestricted duplication classification.
