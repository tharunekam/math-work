# One free prime with an unrestricted exponent

Fix positive H. There is an effective finite enumeration of all primitive coefficient charts and six distinct named positive inputs whose reciprocal presentation has G=gcd(K,V)=H q^b for any prime q not dividing H and any positive exponent b. The coefficients K,V and the six input heights have no bound in this statement. Different common scalings of the same reciprocal system yield the same primitive chart. In particular fixing the part of G outside a single prime suffices for a finite complete search.

## Common slopes

Use the reciprocal equation of ReciprocalHuff.md. Orient each ratio toward the larger q-valuation, so R=q^B ξ and S=q^D η with B,D≥0. The positive rationals ξ,η belong to the finite set of coprime placements u/v with uv dividing H. When a q-exponent is zero use the orientation R>1 or S>1. A nonzero q-exponent can give a directed ratio below one. Account for that orientation using the exact expression

    λ²=V/K=R(S−1)²/[S(R+1)²].

The kernel of the H-part of either directed ratio is fixed across all rows, as its valuation differences have the parities of the corresponding product. Write ξ=κu²,η=νv² with u,v positive rationals. The possible leading values sqrt(η/ξ) are sqrt(ν/κ)·v/u.

Put C=v_q(K)−v_q(V). Write c_R=v_q(R+1) when B=0 and zero otherwise, and c_S=v_q(|S−1|) when D=0 and zero otherwise. Direct valuation of λ² gives

    D=B+C+2(c_S−c_R).

For B,D>0, D−B=C. When R,S>1, the correction multiplying q^(C/2)sqrt(η/ξ) to obtain λ is (1−1/S)/(1+1/R). If R,S>W>1 this correction lies between (W−1)/(W+1) and 1. Choose a computable T≥H+1 such that for each kernel pair the intervals for different leading values are disjoint whenever q^B,q^D>T. For example each ratio between two of the rational factors v/u has reduced numerator and denominator ≤H²: square the ratio and use the four H-bounded coprime placements, then take square roots. Thus a sufficient threshold is T=max(H+1,H(2H²+1)). The checker may use the exact successive gaps between the finitely many v/u and use T≥H+1.

For equal leading value the quotient S/R is fixed, and λ together with this quotient determines R uniquely on R,S>1. Equivalently the curve s=2 asinh(λ cosh(r/2)) in r=log R,s=log S has 0<s′<1 there. Hence among six distinct proper orbits at most one has both q^B and q^D greater than T. Call it the high row. The other five rows are bounded on at least one side.

## A fixed prime q

Choose m minimal with q^m>T. Boundary valuations c_R,c_S are less than m because the relevant coprime placements are u/v with u+v≤H+1. If |C|≤3m the five rows have B,D≤6m by the valuation identity. The set of λ², C and the two required parities of B,D for these rows is finite and effectively enumerated.

For C>3m the exponent D always exceeds m. A low row must have B<m. Given B,ξ,η put

    R=q^B ξ,   A=q^(B−2c_R)η,   E=q^C.

Then S=EA>1 and

    λ/sqrt(Eκν)=b₀+b₁/E,
    b₀=q^(B−c_R)uv/(1+R),    b₁=−b₀/A.

Two distinct rows cannot have identical intercept and slope: their ratio determines A, after which the intercept determines R up to inversion, and a fixed unordered R is one orbit. Thus every actual six supplies two distinct low lines determining a positive integer E by their rational intersection. Filter E for the required q-power and equality with the other low lines. For C<−3m use instead E=q^(−C), S=q^Dη, A=q^(D−2c_S)ξ. Now R=EA>1 and

    (1/λ)/sqrt(Eκν)=b₀+b₁/E,
    b₀=q^(D−c_S)uv/|S−1|,    b₁=b₀/A.

The same uniqueness argument uses sqrt(S)/|S−1| on unordered ratios.

To recover the possible high row from any selected λ,C, take z=sqrt(λ² q^(−C) ξ/η). Necessarily z is rational with 0<z<1. It gives directly

    q^B=(q^(−C)/η+z/ξ)/(1−z),    D=B+C.

Check both exponent parities, q^B,q^D>T, and the original rational equation. This enumerates all compatible rows in each finite surviving system. No iteration up to an unknown exponent or numerical logarithm reduction is involved.

## All large q at once

For q>T any row with both q-exponents positive is the unique possible high row. There are at most floor(τ(H)/2) boundary rows because a fixed zero-exponent side has at most τ(H) directed placements in its given kernel, and inversion pairs them. Indeed no boundary cancellation occurs when q>H+1. Therefore D=B+C for every row: if C>0 the only zero exponent is B=0; if C<0 it is D=0; if C=0 both vanish together. For τ(H)≤9, six rows are impossible in this range.

For arbitrary H and C>0, at least five boundary rows have B=0. The two low-line equations above hold with A=η, R=ξ and E=q^C, independent of q. Two distinct rows therefore give finitely many possible E, hence finitely many primes dividing those E. The case C<0 is identical using the reverse lines. For C=0 all the boundary rows are already in the finite H-placement set and fix λ. The possible high row directly determines q^B for each possible pair ξ,η. If no high row occurs, adding q to a common scalar in the presentation has no effect on the chart. The finitely many fixed q≤T were handled in the preceding section.

For each resulting proper system also include its possible self-paired source, R=1: its S solves (S−1)²/S=4λ² and gives at most one unordered rational S>1. The two right-branch coordinates per proper row, the possible self-paired coordinate, and all named origins are finite and explicitly reconstructed in ReciprocalHuff.md. The source origin of a genuine six is among those coordinates. To test the exact rather than divisibility gcd class, take the minimal simultaneous integer realization. Every other integer realization is an integer multiple, since these row entries together have gcd one. Its product gcd is multiplied by the square of that common factor. This final factorization test and exact square checks introduce no extra models.

## Two-prime specialization

For H=p^a and q>2H with p odd, both numerically directed ratios exceed two: at q-exponent zero they are positive powers of p. No boundary cancellation occurs. The possible leading values differ by factors at least p, whereas the correction is in (1/3,1). Thus at most one proper reciprocal row exists. For p=2 and q>4H the correction lies in [1/2,1) unless S=2, since otherwise S≥4 and R≥2. The S=2 factor pair is unique for fixed V. There are at most two proper rows in all. These sharper thresholds permit direct finite work even when b has no bound.

The companion unbounded-cube.py implements the fixed-p^a calculation. Its specialized cofactor and q-valuation tests are applied before counting. Small primes q<p are included. A second implementation frozen-cofactor.py accepts arbitrary H with τ(H)≤9, permits all independent H-placements within their kernel, and computes the finite cutoff from the exact rational slope gaps. This gives an independent overestimate when H=p^a. The results are statements about the whole sector in b and all magnitudes of K,V.

The reproducible reference census one-free-prime-results.json contains 638 finite prime rows for eight prime powers and ten composite cofactors; the proofs above cover all remaining q. No system in these eighteen sectors has six proper orbits. Together with the previously established prime, square of a prime and one-prime support exclusions this excludes every cofactor 1≤H≤24. Run `python3 verify-frozen-frontier.py` in this directory for a fresh recomputation and exact comparison.
