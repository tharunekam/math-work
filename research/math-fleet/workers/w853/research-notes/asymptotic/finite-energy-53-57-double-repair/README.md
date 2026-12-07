# Repaired finite path-distance comparisons

For each order \(n\), let \(D_{ij}=|i-j|\), and extend a permutation \(f\) of \(1,\ldots,n-1\) by \(f(0)=0\). The certificate compares the permanent of the matrix with entries \(f(D_{ij})\) to the natural permanent. The displacement energy \(L=\sum_{d=1}^{n-1}(f(d)-d)^2\) is even because the displacements sum to zero. Energy zero singles out the identity.

The computation checks every positive energy below the continuous comparison. It requires a strict lower bound exceeding the order-specific upper enclosure for the natural normalized permanent. Variance-cell endpoints and the final comparison use exact integers or rational numbers. After a local test, the direct calculation extends from the least raw variance permitted by a local failure through its certified maximum. The continuous estimates cover \(.054\le L/n^2\le .126\) and \(L/n^2\ge .126\). Order 57 also uses an odd reflected comparison on \([170/3249,.054]\).

| Order | Positive even energies in the finite calculation | Next energy |
|---|---|---|
| 53 | 2 through 150 | 152 |
| 54 | 2 through 156 | 158 |
| 55 | 2 through 162 | 164 |
| 56 | 2 through 168 | 170 |
| 57 | 2 through 168 | 170 |

The degree-five connected Wick term uses its full variance product. The positive Fourier block retains the unconditional Schur bound. The signed perturbation and the negative spectral tail have their own bounds. The exact-energy signed-primitive and squared-row assignment prices are applied only in their certified ranges. For upper energies without a primitive price, the comparison omits this optional strengthening.

At order 53 and energy 58, six surviving threshold cells lie inside the historical ten-cell union. Regenerating its 17-feature assignment graph visits 53,204 prefixes and produces 3,424 surviving permutations. The 76 tangent planes cover these leaves with a least surplus of 1,378,650 billionths over the prescribed positive log-permanent margin. At energy 60, the direct comparison already covers the locally admissible region. The other threshold-only shells have empty exceptional sets.

For the odd-order central-column test, write \(a_i\) for the nominal dimensionless natural scale in billionths and \(v_{\max}\) for the verified upper ratio of moving to natural scale. Let \(c=(n-1)/2\) and let \(r\) be the greatest integer with \(r(r+1)\le L\). An individual displacement of size \(k\) costs \(k^2\) at its own slot and at least \(k\) in squared displacements elsewhere. Each off-diagonal central entry is therefore at most
\[
\frac{a_i a_c\min(n-1,|i-c|+r)(1+10^{-6})^2v_{\max}^2}{10^{18}n^2}.
\]
When this quantity is at most \(1/20\), the established odd reflected-block inequality permits the loss \(49/400\), with the block factor capped at \(119/100\). The unconditional odd loss is \(1/4\). The \(1+10^{-6}\) natural-scale enclosure is certified when computing each order's prices.

Run `node run-cold.js 53` for order 53, substituting the appropriate order number. The `--use-verified-inputs` option loads pinned signed prices and calibrated inputs. Both modes recompute the finite comparisons, the required graph and the continuous shelves. The pure V8 entry `packed-replay.js` takes a synchronous text reader relative to this directory, an integer order and an optional `{fullInputs:false}` setting. Each complete result concerns the specified order only.
