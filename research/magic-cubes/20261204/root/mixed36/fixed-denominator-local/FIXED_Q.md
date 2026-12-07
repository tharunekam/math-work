# Fixed-denominator local exclusion on the smallest strip

For the strip with lower column (2,9,33) and upper column (15,16,34), no new rational third column has reduced common denominator q at most 10¹². This calculation excludes the candidates using only congruences. On the infinity descent class, independently of any q bound, every possible denominator is divisible by the 92-digit integer in result.json. These results concern this strip. The unrestricted nine-cube problem remains open.

## The three inputs to the local tests

Write D=721, E=35929 and F=35208. In the Eisenstein basis (1,ω), the ordered forms are y−ωx, z−ωx and (z−ωy)/g, with g=gcd(y,z). Each equals its listed representative δ times an Eisenstein cube. The three rows below are the full survivors of the simultaneous descent. The last column gives an actual point exhibiting each class.

| g | representative 1 | representative 2 | representative 3 | (x,y,z,q) |
|---:|---|---|---|---|
| 3 | 9−2ω | 33−2ω | 11−3ω | (2,9,33,1) |
| 2 | 16−15ω | 34−15ω | 17−8ω | (15,16,34,1) |
| 1 | 1−ω | 1−ω | 1−ω | (1,1,1,0) |

The earlier all-height calculation for this strip proves that a genuinely new column requires four distinct split primes dividing q. One realizes each signature XY-only, XZ-only, YZ-only, and three distinct. A signature records which of the three numerator residues coincide. The full proof and original integral-level checks are in the checkpoint-36 evidence.

## Generating a superset of denominators

For any split p dividing q put r=y/x, s=z/x mod p. Both r and s are cube roots of unity. For each embedding ω↦w in the p-adic integers, fix one normalized pair of residues (R,S) from (1,r), (1,s), or (r,s). The corresponding cube gap is n=D,E,F, and g₀=1,1,g. If S≠wR mod p, the Eisenstein form has valuation zero and its unit cubic character is χ(x)χ((S−wR)/g₀). If S=wR, the identity

    (b−wa)/q³ = n/(b²+wab+w²a²)

shows that its valuation modulo 3 is v_p(n), and its unit character is χ(x)χ(n_unit/(3w²R²g₀)). Here χ is the cubic residue character. We used χ(x⁻²)=χ(x), and the unit part of q³ is a cube. Compare to the valuation and unit part of the specified δ at each embedding. All six tests must give the same χ(x). All rational norms of δ in this calculation have valuation at most one at a split p, so lifting w modulo p² suffices even at the bad split primes. The program enumerates both choices of primitive cube root for each of the four orientations.

The first four primes per signature suffice to minimize the product of four distinct witnesses. The other three signatures can occupy only three smaller primes. A prime in one signature for q≤10¹² is at most floor(10¹²/minimum product of three distinct primes in the other signatures). The source derives all twelve bounds, enumerates the prime supports in the resulting intervals, and deduplicates the four-prime radicals. Multiples of each radical form a complete superset. The finite covers have q coprime to 6. The initial list for the infinity cover requires 6|q; subsequent congruences impose the stronger 18|q and retain the validity of this superset. The three lists contain 0, 719 and 5,587 denominators.

## Independent fixed-q residue test

For each selected m=pᵏ form every possible Eisenstein cube modulo m. Multiplying by δ produces a table of locally primitive (a,b) with b−ωa=δγ³. On the last pair multiply both coordinates by g before testing membership for y,z. For each fixed q mod m directly enumerate x and all simultaneous residues satisfying y³=x³+Dq³ and z³=x³+Eq³. All three lookup tables must accept the same tuple. Joint primitivity excludes p|x,q. A prime dividing g cannot divide q. At 3 the known common exponent of 1−ω determines whether q is a unit. These tests are necessary at each modulus; retaining a tuple does not assert a global point.

| m | g=3 | g=2 | infinity |
|---:|---:|---:|---:|
| initial | 0 | 719 | 5587 |
| 81 | 0 | 241 | 1252 |
| 11 | 0 | 234 | 30 |
| 19 | 0 | 68 | 28 |
| 73 | 0 | 25 | 0 |
| 109 | 0 | 2 | 0 |
| 127 | 0 | 0 | 0 |

## Mandatory factors on the infinity class

Modulo 2 the Eisenstein ring is F₄, so all nonzero cubes are 1. The three first representatives force (y,x)≡(1,0),(0,1),(1,1), respectively, and only the last gives even q. At 3 on the infinity class write (y−ωx)/(1−ω)=(m+nω)³. Its imaginary coefficient is (y−x)/3=3mn(m−n). The element m+nω is a unit at 1−ω, hence m+n≠0 mod 3 and 3 divides at least one of m,n,m−n. It follows that 27 divides y−x. Since v₃(D)=0 and x,y are units, v₃(y−x)=3v₃(q)−1. Therefore 9 divides q.

For each rational prime between 5 and 600, normalize the two cube equations by a nonzero q modulo p. At split p the unit q leaves three possible cubic characters in the Eisenstein forms; the scan tests each class simultaneously on the two components. At inert p all rational units are cubes in F_{p²}, so a single unit representative suffices. Exactly 42 tested primes admit no unit q on the infinity class. The direct ring-cube algorithm then checks every q residue, including zero, at each of those 42 primes and finds precisely the singleton {0} each time. Their product times 18 is the unconditional divisor reported in result.json. An independent implementation using multiplication in (Z/mZ)[ω] also recovered the six fixed-q counts and all 42 primes.

Reproduce the receipt with Node.js.

    node verify.cjs > replay.json
    cmp replay.json result.json

All modular arithmetic in the JS implementation stays within the exact-integer range of binary64. In the prime search p≤1,274,033, products of residues are reduced between multiplications, and the lifted unit coefficients use at most 34p². Radical products accepted into the lists are at most 10¹². A comparison that rejects a much larger product is never used as stored arithmetic. The 92-digit mandatory divisor uses BigInt.
