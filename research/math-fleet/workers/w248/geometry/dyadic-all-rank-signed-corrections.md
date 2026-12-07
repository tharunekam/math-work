# Exact signed-to-projective sphere corrections at seven dyadic levels

Let P_n(z) be the ordinary distance enumerator of the original signed four-mark Cayley graph in SL(2,Z/n). Let H_n(z) be that of the quotient by +/-I with the three projective marks s,t,t^-1. The following identity holds for the entire (possibly individually unknown) rank polynomials:

    P_n(z) = 2 H_n(z) - 1 - 2z - z^2 + 2 z^a + 2 z^(a+1).

| n | a, first rotating tie | Integral determinant-one candidates exhausted at a-1 |
| ---: | ---: | ---: |
| 1024 | 45 | 2106 |
| 2048 | 51 | 9346 |
| 4096 | 56 | 22971 |
| 8192 | 61 | 56723 |
| 16384 | 66 | 142056 |
| 32768 | 70 | 195445 |
| 65536 | 75 | 489771 |

In particular at 4096 the correction degrees are 56 and 57, and at 65,536 they are 75 and 76. At all other ranks >=3 the full original signed coefficient is exactly twice the projective one, independent of the still undetermined remaining rank values.

## Proof

For even n, parity is preserved both before and after quotienting by +/-I. If a projective geodesic contains a rotation, switching the central sign of that rotation realizes both signed lifts at the projective length. An exceptional point must consequently be a pure translation T^k all of whose projective geodesics are pure. Choose the circular absolute exponent K<=n/2. When there is no rotating spelling of length <=K, the positive lift has distance K and the negative lift has distance K+2. The latter upper bound uses S^2=-I, and parity and the absence of a rotating geodesic give its matching lower bound.

Here all listed a are < n/2. The existence of a nonpure integral lift W congruent to T^a with projective length <=a is sufficient for both signs at every K>=a: extend its rotating spelling by K-a translations. If that spelling is longer than the finite minimum, the actual shorter spelling cannot be pure and still realizes both signs. Reflection treats negative exponents. Conversely the certified absence at K=a-1 excludes rotating spells of length <=K for every smaller K: a hypothetical one extends to K=a-1. An integral pure translation representative at length <=K must realize a minimal absolute exponent K, and in the infinite projective group its unique shortest spelling is pure. Thus the search for integral W with nonzero lower-left coordinate suffices. There is one delayed point at K=0 and two at each K=1,...,a-1; the signed enumerator differs from twice the projective enumerator by (z^2-1)(1+2z+...+2z^(a-1)), which expands to the stated formula.

For n=4096 the rank-56 witness is [[1138689,-483272],[-2953216,1253377]]. The coordinate attestation gives an explicit signed determinant-one integer witness at every upper endpoint and the complete bounded candidate census at its predecessor. The fixed-target congruence enumeration uses C=nc and b=k+nv, reduces tr((W-I)/n) modulo n, and solves the remaining quadratic congruence by prime powers; the Euclidean normal form gives exact integral projective length. Its method and original signed coordinate conventions are those at f1ea77823248bb3a3cea4df3c5bcf2673f19dcec. Odd k requires the identical determinant equation. Against a complete ordinary signed BFS at n=64, the fixed-target version also reproduced every odd k from 1 through 31.

Run `node geometry/verify-dyadic-first-rotation-ties.mjs` to repeat every complete preceding-radius absence and verify the positive integral witnesses in the table. These are exact all-rank lift relations and do not assert projective or signed unimodality.
