# The sharp extreme rays of six original signed cones

Inside each of the six original cones below, take the convex hull of its normalized extreme points whose exact sparse-half minimum is 1/50. Two explicit, equally weighted assignments of physical half vectors certify the sparse-half bound throughout that entire hull. Each assignment is specified at each corner and interpolates feasibility under arbitrary real convex combinations. The other extreme rays all have exact minimum at most 4/225. This calculation does not by itself certify mixtures including those other extreme rays.

| Signed root | Extreme rays | Sharp rays | Sharp rays on more than five sites | Checked sharp pairs | Tight averaged pairs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 105 | 4001 | 9 | 3 | 45 | 36 |
| 225 | 4936 | 13 | 7 | 91 | 85 |
| 146 | 3231 | 15 | 7 | 120 | 111 |
| 102 | 4134 | 17 | 9 | 153 | 122 |
| 163 | 2306 | 15 | 7 | 120 | 99 |
| 125 | 3148 | 10 | 6 | 55 | 34 |

All extreme-point minima come from enumerating one full set of occupied coordinates and an optional fractional pivot. Transferring mass between any two fractional coordinates leaves a concave quadratic in the transfer parameter, so some minimum is an endpoint of the feasible box with its mass fixed. The integer program computes each unordered edge energy and its denominator before comparison. It uses only the signed constraints and physical vertex ordering of the original problem.

All the sharp points are balanced blow-ups of C5 on their occupied vertices. Equal open neighborhoods partition the support into five independent parts. Between adjacent quotient parts all original edges are present, and each part has exactly one fifth of the total capacity. Six-site examples have twelve minimizing endpoints. Seven-site examples occur as well. For root 105, three of its nine sharp points split one quotient part between original vertices 9 and 14. A method checking only five equally weighted occupied vertices misses these points.

At each sharp corner, enumerate the minimum endpoints that fill the maximum independent owner. The last tenth of the total mass lies in one of two quotient parts. Choose an ordered pair of endpoints, one from each part, and enforce the following constraint for every two corners, including pairs of identical corners. Write S and T for their integer capacity sums, y and z for doubled integer half-vectors, and A for the actual adjacency matrix. The two choices must satisfy

```
25 (y₀ᵀAz₀ + y₁ᵀAz₁) ≤ 8 S T.
```

All terms in this inequality are integers. After division and bilinear expansion, the normalized unordered energy averaged over the two interpolated halves is at most 1/50. Therefore at least one of the two is a sparse half at each requested capacity.

Run `node verify-weighted-sharp-hull.mjs 105`, replacing 105 with the desired source index. The program recomputes the original physical extreme rays, their full box minima, the quotient graph, and the two certified policies. Both the per-corner data and both explicit half assignments are kept in the matching `extreme-minima-*.json` and `weighted-pentagon-menu-*.json` files.
