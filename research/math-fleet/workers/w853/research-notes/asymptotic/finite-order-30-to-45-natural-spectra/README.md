# Reflected spectra and natural-permanent comparisons for orders 30 through 45

The reflected scaling bound at each order uses the certified upper endpoint of the actual natural permanent. These are sufficient even energy cutoffs in this argument. Together the order-specific endpoints certify 38 additional order–energy pairs compared with the previous common 1.198 endpoint. A smaller energy can still be proved by a different certificate. The table also records the parity dimensions in the separate 600-root spectrum verification.

| Order | Previous reflected cutoff | With actual natural permanent | Odd + even roots |
| --- | --- | --- | --- |
| 30 | 164 | 162 | 15 + 15 |
| 31 | 176 | 174 | 15 + 16 |
| 32 | 186 | 184 | 16 + 16 |
| 33 | 198 | 196 | 16 + 17 |
| 34 | 210 | 206 | 17 + 17 |
| 35 | 222 | 220 | 17 + 18 |
| 36 | 236 | 232 | 18 + 18 |
| 37 | 248 | 244 | 18 + 19 |
| 38 | 262 | 258 | 19 + 19 |
| 39 | 276 | 270 | 19 + 20 |
| 40 | 290 | 284 | 20 + 20 |
| 41 | 304 | 298 | 20 + 21 |
| 42 | 320 | 312 | 21 + 21 |
| 43 | 334 | 326 | 21 + 22 |
| 44 | 350 | 342 | 22 + 22 |
| 45 | 366 | 358 | 22 + 23 |

Each spectral receipt includes one bracket per real root of the two reflected blocks of the centered natural matrix, in units of 10^(-12), and certified two-mode bounds. The Jacobi routine supplies trial root positions. Sign changes of the exact characteristic polynomial and disjointness certify the roots. The scale residual and overlap checks control the enlargement to the physical spectrum. The odd-order middle row is included in the even block. The order-46 proof supplies the capacity reasoning and exact degree-eight exponential lower polynomial used in the threshold computation. [Reflection argument](https://github.com/tharunekam/math-work/blob/c3f9426a08f09c9c89120c4f16457cf24f397231/research/math-fleet/workers/w853/research-notes/asymptotic/order46-foundations/original-reflection-proof.md) [Order-46 predecessor](https://github.com/tharunekam/math-work/tree/c3f9426a08f09c9c89120c4f16457cf24f397231/research/math-fleet/workers/w853/research-notes/asymptotic/order46-foundations).

Run `node run.js` in this directory. It reads both original permanent datasets on the worker branch, reconstructs each physical scale, rechecks the two-mode and full spectral calculations, and regenerates all sixteen descending threshold comparisons. The registered problem still requires all band permutations at every order.
