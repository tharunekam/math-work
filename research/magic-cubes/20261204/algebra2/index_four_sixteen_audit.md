# Review of the index-four exclusion and index-sixteen configuration

The index-four argument is exhaustive for a largest-height axis on a torsion-free rank-one difference curve. It uses the previously reviewed inequality (n^2\le 2k^2+4) for the signed indices of neighbors. With (k=4) this gives (|n|\le6). The pivot itself is unavailable, both half indices are excluded by the positive-rectangle height lemma, and two positive neighbors cannot be the negatives of each other. At least one neighbor must therefore have signed index in (±3,±5,±6).

For the independent calculation, choose the generator sign so that the pivot is (4G). A rational root pair for (G) can be scaled to ((1,u)) on the difference curve. An axis at zero would give a torsion flex. The finite degeneracies (u=0,±1) give a flex, a singular cubic, or a torsion point, respectively. This chart allows either sign of the unnormalized roots. The pivot ratio and the neighbor are (Y_4/X_4,X_n/X_4); undefined quotients cannot represent a positive normalized pair. The accompanying check reconstructs the maps by chords on the plane cubic and computes both homogeneous charts. The pivot degree is 16, and its maximum coefficient absolute sum is 83.

| Signed index | Neighbor degree | Exact possible gcd power of 3 | Height cap |
|---:|---:|---:|---:|
| 3 | 24 | 6 | 5 |
| −3 | 24 | 6 | 4 |
| 5 | 40 | 10 | 2 |
| −5 | 39 | 10 | 1 |
| 6 | 48 | 12 | 1 |
| −6 | 48 | 12 | 1 |

The finite resultant and the gcd of the leading homogeneous coefficients have no prime factors other than 3. For each exponent e the code checks every primitive projective class modulo (3^{e+1}), representing it by either x or by a reversed x divisible by 3. Common divisibility occurs at e and disappears at e+1. For a proposed height cap C, an exact dyadic Taylor interval calculation proves that the maximum absolute value of the two forms on either normalized real unit chart exceeds (83\cdot3^e/(C+1)^{d-16}). Multiplication by the appropriate power of the generator height gives the desired comparison. The independent enumeration at height at most five found exactly 13 positive pivots. Twelve have zero eligible neighbors. The remaining generator parameter (u=3/4) gives pivot 8467676481/2228010160 and a single neighbor 7576876671/2228010160 of index −1. This excludes index four within the stated hypotheses.

## Positive index-sixteen control

Starting from (d=10001^3-10000^3=300030001), the independent program doubles the integral Weierstrass point ((12d,36d\cdot20001)) four times. Inverting the Fermat correspondence and scaling by the index-sixteen lower root reproduces six distinct positive roots on three equal-gap rows. The bit lengths of the three axis heights are 3301, 3291 and 3096. PARI/GP on the minimal model [0,0,1,0,−607621510125405007] independently gives algebraic rank bounds [1,1] and torsion order one. The established uniform height bound gives index at most 13 for the original point. The independent Jacobian-coordinate group law certifies its indivisibility at all six primes through 13 using the indicated good reductions. This proves full-group pivot index sixteen.

The accompanying unbounded-parameter control also checks. The quotient map (u=-X/Y) on the fixed Fermat cubic has degree three and commutes with multiplication, making the pivot ratio map of degree (k^2). For the lower-coordinate ratio, the shared poles and shared zeroes of the two pulled-back flex functions are disjoint, have the stated multiplicities, and exhaust cancellation. Bézout identifies the common preimage condition (n/g\equiv k/g\pmod3). This yields degrees 256,255,240 for these three functions. The projective height comparison and the limit as (u\to1^+) therefore give the claimed two-neighbor family. Specializing along large multiples on a fixed positive rank-one curve keeps the rank fixed while allowing the pivot's full-group index to vary.

## Opposite curves and the missing axis

The two opposite curves arising from the specific index-sixteen seed have trivial rational torsion. The five exceptional finite Fermat ordinates reduce the possible torsion to the cube classes of D and D/2, both checked to be noncubes. The normalized height of a nontorsion point is positive and its minimum exceeds 9/5 when measured in bits. For each of the two curves the independent check reconstructs both rational points and their sum, computes the Fermat ordinate, then bounds each squared length from its exact bit length. Polarization and the elementary Gram eigenvalue bound reproduce the two lower bounds (19701/2) and (18543/2).

For an additional axis root (x>1) assume **H(x)≤H(r)**, where r is the original index-sixteen pivot. The unreduced ordinate (1+2x^3/(s_i^3-1)) has height at most (2H(s_i)^3H(r)^3). The two resulting squared-length upper bounds are 19779 and 19194. Thus an additional point in the respective known integral lattices must have coefficients satisfying (0<m^2+n^2\le2). On each curve all eight signed pairs fail at least one of (x>1, x\ne r, H(x)\le H(r)), even before checking the other row's cube.

The minimum-norm estimate and the planar lattice determinant inequality bound the index of the known lattice in its rational saturation by 6334 and 5959. The independent program reads each original TSV without regenerating or trusting its discrete logarithms. It checks exact coverage by every prime through both bounds and verifies each claimed direction using projective Weierstrass addition. For a row ((a,b)), the projected points U,V are killed by ℓ, at least one is nonzero, and (bU=aV). Consequently multiplication by ((p+1)/\ell) after reduction imposes (am+bn=0\bmod\ell) on any ℓ-divisible (mP+nQ). The two rows have nonzero determinant. All 824 and 781 prime certificates pass. The relation holds on good reduction because (p\equiv2\bmod3) and #E(Fp)=p+1, by the bijection of cubing. Thus both known sublattices are saturated in their own rational planes even if their ambient ranks exceed two.

Any fourth axis satisfying the height order must therefore add one independent point on each respective opposite curve. Both rational ranks would be at least three. The full ranks of these two curves and extensions at greater missing-axis height remain undetermined.

Reproduce with `python index_four_verify.py` and `python index_sixteen_verify.py` in this directory. The only preceding local import is the independent Fermat-plane group law in algebra/full_grid_index_audit.py. The rank command on the minimal model is
`E=ellminimalmodel(ellinit([0,0,0,0,-432*300030001^2])); [ellrank(E)[1..2],elltors(E)[1]]`.
