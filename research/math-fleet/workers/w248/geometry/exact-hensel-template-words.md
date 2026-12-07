# True signed distances and geodesic counts for a projective matrix template

Fix an integral matrix \(L\) of determinant \(m>0\), \(u\bmod n\) satisfying \(m u^2=1\bmod n\), and a cap \(d\). For \(n>2\) and \(uL\) outside the signed translations, the following determines whether there is an original four-generator signed word of length at most \(d\) to \(uL\), its true minimum length, and the number of shortest literal spellings to this one signed target.

Write \(\alpha=((3+\sqrt{13})/2)^{1/4}\). The signed integral word norm bound is \(\lVert W\rVert_2\le\alpha^{d+1}\) for products of at most \(d\) marks. Choose integer \(H>\alpha^{d+1}\), \(H_C\ge H\|\operatorname{adj}L\|_2\). Every eligible integral lift \(W\) yields \(C=(\operatorname{adj}L)W=sI+nX\) with \(s=mu\bmod n\). Since \(\det C=m\), its trace obeys
\[
 \tau\equiv 2s+(m-s^2)s^{-1}\pmod{n^2}.
\]
An inverse of \(s\bmod n\) suffices since \(n\mid(m-s^2)\). The largest singular value \(\sigma\) of \(C\) is at most \(H_C\). Therefore \(|\tau|\le H_C+\sqrt m\) and \(|C_{11}-C_{22}|\le H_C\), the latter from \((C_{11}-C_{22})^2+(C_{12}+C_{21})^2=(\sigma-m/\sigma)^2\). All entries have modulus at most \(H_C\).

For each trace put \(\ell=(\tau-2s)/n\), \(\delta=(m-s^2-ns\ell)/n^2\). Try every allowable \(x=X_{11}\); then \(X_{22}=\ell-x\) and \(X_{12}X_{21}=x(\ell-x)-\delta\). Enumerate all signed divisor pairs, or both coordinate axes if the product vanishes. Retain integral \(W=LC/m\) inside the height box. This covers every qualifying integral lift. For each \(W\) compute the exact integral projective length and its rotation-marked geodesic polynomial \(P_W(z)\) by the four-endpoint positive-word recurrence in geometry/weighted_integral_distance.py. Among the minimal lifts sum \(P_W(1)\) for the projective count and \(P_W(2)/2\) for the literal signed count to \(uL\). Each projected geodesic has a rotation because the target is outside the signed translations. Choosing the sign of one rotation interchanges the two possible signed products. Each projective integral lift has exactly one signed representative reducing to \(uL\), so no shortest spelling is counted twice.

For fixed \(L\) there are \(O((1+H/n^2)(1+H/n))\) trace/diagonal slots. Per trace, factor its quadratic-value interval by sieving primes up to \(O(1+H/n)\) along the at most two modular roots for each prime; handle the prime two directly. This takes \((1+H/n)H^{o(1)}\) expected arithmetic operations with randomized modular square roots, including divisor enumeration and the at most two zero products. Exact length and weighted path counts use Euclidean runs, at most logarithmically many, with \(O(d)\)-bit word counts at the cut. The overall expected bound is \((1+H/n^2)(1+H/n)H^{o(1)}\). At \(d=2\log_\alpha n+o(\log n)\) this is \(n^{1+o(1)}\). The supplied JavaScript uses deterministic nonresidue trials, bounded numerical ranges, exact large-integer counts, and 100000-slot memory segments. The asymptotic sieve can use a single full interval per trace or bucket the root progressions. Its outward height cutoff uses a Lucas recurrence, exact integer fourth root, and an exact Gram-matrix positivity test.

## Original terminal matrices at 1511

The full signed traversal at 1c7689c77a335d1829bd5df9d881f0760052892c found 12 vertices at diameter 52. These consist of \(\pm A_m,\pm T A_m T,\pm T^{-1}A_m T^{-1}\), where \(A_m=u_m\left(\begin{smallmatrix}0&m\\-1&0\end{smallmatrix}\right)\), \((m,u_m)=(2,176),(3,522)\). Reflection and sign give four types. JSON records all winning integral matrices and traces.

| \(m\) | rows of \(L\) | winning lifts | projective geodesics | literal shortest words to one signed target |
|---:|---|---:|---:|---:|
| 2 | (0,2),(-1,0) | 12 | 160 | 525312 |
| 2 | (1,-1),(1,1) | 16 | 376 | 1082880 |
| 3 | (0,3),(-1,0) | 40 | 1056 | 6832128 |
| 3 | (1,-2),(1,1) | 38 | 872 | 3927552 |

The least absolute trace in the second congruence class is 1025162 and occurs in no winning lift. Winners have relative trace -1257959 or 3308283. Independently, a true projective four-coordinate half-ball of 1663876 elements was joined against all terminal vertices and all 40 exterior neighbors. Its recursion evaluated the rotation polynomial only at the 4370 active predecessor states. All 26 projective target polynomials, including the 20 exterior classes at rank 51, are tabulated. Both total counts agree with the trace sieve on all four rows. A separate literal signed four-mark traversal matched 264 generic targets, including 430 winning integral lifts at 14 levels from 3 to 31.

## Actual flat four-cycle and its two translation directions

For \(R=u(I+S)\) with \(2u^2=1\bmod n\), \(R^2=S\). The matrices \(\pm R,\pm RS\) have equal signed distance by inversion, central sign change on a mixed word, or conjugation by \(\operatorname{diag}(1,-1)\). The last column counts original signed literal shortest spellings to \(R\) alone.

| \(n\) | \(u\) | rank \(R\) | rank \(RT\) | rank \(RT^{-1}\) | literal words to \(R\) |
|---:|---:|---:|---:|---:|---:|
| 7 | 2 | 8 | 7 | 8 | 2 |
| 49 | 5 | 24 | 23 | 24 | 72 |
| 343 | 54 | 40 | 39 | 40 | 3072 |
| 2401 | 1083 | 52 | 51 | 51 | 989184 |
| 16807 | 6120 | 62 | 61 | 61 | 366514176 |
| 117649 | 39734 | 78 | 77 | 77 | 438337536 |
| 1511 | 176 | 52 | 51 | 51 | 1082880 |

In the last four rows these are strict four-vertex maximum plateaus in the original right graph. Translation in either direction descends at every vertex of the cycle. The first three have horizontal translation contacts. Reflection and inversion relate the left translation neighbors to the same table. The data also include six CRT half-word comparisons; at level 2737 the four rotation cycles have four distinct true ranks 47,48,53,54. These are local results and exact computations toward the still open all-modulus adjacent-sphere problem.

Run node verify-projective-template-length-sieve.cjs for the direct controls and the double computation at 1511. Add --all to replay the listed seven-power targets and all their neighboring templates. For the independent composite comparisons use the previously archived Gaussian half-word checker at 0afd0cb6f62ac268a54b7a62f486bcc7ae4a7928.
