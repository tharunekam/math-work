# Five inputs supported on the first fifteen primes for (1,2,c)

Let $P$ be the set of primes at most $47$. Call a positive integer $x$ supported if every prime divisor of $(1+x)(1+2x)$ lies in $P$. For each integer $c>2$, consider the positive integers $x$ for which $(1+x)(1+2x)(1+cx)$ is a square.

**Exactly one coefficient admits five distinct supported inputs.** It is $c=53$, and its complete list of positive inputs is $1,8,12,25,840$. A model $(1,2,c)$ with six positive inputs must therefore have at least two distinct inputs $x$ for which $1+x$ or $1+2x$ has a prime divisor at least $53$. If one of the six inputs is $1$, at least four of the six have this property. The input and coefficient sizes are unrestricted.

## Complete height list

The set of supported $x$ consists of 757 integers. A supported $x$ yields the primitive consecutive pair $1+(2x+1)=2(x+1)$ in the positive $P$-unit equation. Conversely, a row with first summand 1 and odd second summand $b>1$ gives $x=(b-1)/2$. The complete 839,638-row positive table is due to Rafael von Känel and Benjamin Matschke. The earlier [source reduction and certificate](FifteenPrimeAnchor.md) record their pinned data, attribution, CC BY-NC 3.0 terms, normalized SHA-256 digest and the extracted heights. The present verifier uses that list and checks the support and the squarefree part $d_x$ of each product $(1+x)(1+2x)$.

For any such input the square condition is equivalent to $1+cx=d_x y^2$. For each of the 23 moduli in the certificate, the verifier forms all residues of $c$ compatible with each row. It recursively intersects these sets for increasing tuples of distinct heights. An empty intersection excludes that tuple and every extension.

| Distinct heights | Branches tested | Empty intersections | Surviving sets |
|---:|---:|---:|---:|
| Five | 23,420,948 | 23,304,649 | 39,422 |
| Six | 33,729,013 | 33,590,311 | 22,419 |

## All positive coefficients

For each surviving set let $g$ be the gcd of its heights and write $H_i=x_i/g$, $C=gc$. Each congruence condition now becomes the exact equation $1+H_iC=d_i y_i^2$. The fields in the certificate enumerate all positive integer $C$ compatible with three selected rows. Repeated individual square classes give a second, elementary enumeration. If $H_i d_i$ and $H_j d_j$ have the same rational square class, then
$$
[2H_iH_jC+H_i+H_j]^2-(H_i-H_j)^2
=4H_iH_j(1+H_iC)(1+H_jC)
$$
is an integer square. Enumerating the positive divisors of $(H_i-H_j)^2$ enumerates all positive possibilities for $C$. The verifier performs this factorization wherever the certificate uses this case.

For three distinct individual square classes the three pair fields are distinct real quadratic fields. The [single-orbit bound](../../../../projective-grids/SingleOrbitExponentBound.md), the [three-height reduction](../../../../projective-grids/NineUnrestrictedFibers.md) and the permanent `firstSieve` and `balancedOrbits` routines close all exponent heights. The program rederives all three radicands and checks the recorded representatives, effective bounds, final index moduli, tests and recovered coefficients. Each selected field uses three rows actually present in that configuration. It restores $c=C/g$ only when $g$ divides $C$ and tests all five or six original conditions with integer square roots.

Across both calculations the certificate contains 1,248 distinct ordered field computations. They recorded 9,516 representatives and 16,641,309 lifting tests. Twelve six-sets and 27 five-sets use explicit split-pair divisor enumeration. The aggregate coefficient counts are:

| Surviving sets | Only $c=1$ | Only $c=2$ | No positive $c$ | Distinct coefficient $c>2$ |
|---|---:|---:|---:|---:|
| Five heights | 2,002 | 6,188 | 31,231 | One set, $c=53$ |
| Six heights | 3,003 | 12,376 | 7,040 | Zero |

The ordinates for $c=53$ are $18,255,455,1326,250879$, in increasing input order. As a separate unrestricted check, the original fixed-curve solver recovered exactly the following positive inputs.

| $c$ | Square classes | Positive inputs at all heights |
|---:|---:|---|
| 23 | 4 | 1, 10, 840 |
| 53 | 8 | 1, 8, 12, 25, 840 |
| 149 | 6 | 1, 3, 73, 924 |

These three curves suffice when input 1 and two additional supported positive inputs occur, by the earlier anchor theorem. Each has at most five positive inputs. This yields the four-input lower bound on the number of distinct inputs using primes above 47 when the six inputs include 1.

## Reproduction

Run `node verify-unanchored-five-and-six.mjs --all` in this directory. The program replays the field certificates in fresh 25-system processes, then generates both complete modular frontiers and replays all three unrestricted fixed curves. Use `--fields FIRST LAST` for a half-open field interval or `--projection` to check both frontiers and the three ordinary fibers. The field and projection arithmetic was exercised in V8. The Node subprocess wrapper awaits a native run.
