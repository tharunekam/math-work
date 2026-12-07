# Larger complete independence ranges on original mask 22526

Every real weighting of the twelve-site Vega graph on mask 22526 with maximum independent-set mass at most **27/70** admits a half with unordered energy at most 1/50. On the original difficult U2 price region and its reflected U32 region, the energy is at most **999999/50000000** throughout this closed range. On the U34 region this stronger energy bound holds all the way through independence mass **43/110**. The preceding original 79-region forest supplies the weak inequality on all remaining regions. The difficult regions in the all-weights reduction have owner 668, whose mass equals the maximum independent-set mass.

| Original price region | Entire independence cap | Genuine cap generators | Distinct doubled-half assignments checked | Exact mixed coefficients |
|---|---|---:|---:|---:|
| U2 (and its physical reflection) | 27/70 | 3,431 | 126,947 | 5,887,596 |
| U34 | 43/110 | 4,334 | 143,022 | 9,393,945 |

The two upper caps are the next attained independence levels of original extreme rays above the previously certified 77/200 and 39/100. The statement includes all real interior weights of the clipped price polytopes and all their faces. The larger still-unchecked independence ranges remain outside this result.

## Physical witness and all-coefficient check

Reconstruct the original price cone and intersect its true edges with the new cap hyperplane. For each generator v of coordinate sum S and each original lottery rule, the certificate chooses one of the two literal orderings and fills a doubled half y greedily to mass S under capacities 2v. Feasibility is checked separately at every generator. For an arbitrary convex combination of normalized capacity generators, select the original common lottery rule and mix its literal halves with the same coefficients. Each such outcome is a physical half.

Let A be the original symmetric adjacency, T the sum of the common positive lottery weights and Y the physical doubled halves. The mixed unordered cost in units of 1/50 between primitive generators i and j is 25 times the weighted sum of yᵢᵀAyⱼ divided by 4T SᵢSⱼ. The proof subtracts a nonnegative sum of signed squares from one minus this cost. Each generator initially inherits its signed square coordinates from one old lower vertex. There are 66 and 58 explicitly corrected rows in the respective charts. The supplied signed integer coordinates, in thousandths of the old units, need no continuity assumption. The fields are linearly interpolated by the same convex coefficients as the physical halves.

The exact checker subtracts the fixed uniform slack 1/1000000 from every mixed entry and checks all 15,281,541 resulting quadratic coefficients. In these two certificates all off-diagonal entries are strictly positive after the subtraction and every diagonal is strictly positive. Thus the squared-slack terms and the remaining quadratic give the energy bound (1−1/1000000)/50 for every weighting in each chart. In particular the result covers far more weights than finite tests on the generators themselves.

Run `python verify_transported_caps.py transported-cap-certificate.json` with Python, NumPy and a C++17 compiler. It reconstructs the true physical source geometry, binds the prior original generator checksums, verifies the literal half mass and box constraints, proves integer bounds before selecting machine arithmetic, then checks the complete symmetric coefficient matrices. The retained exact results are in `transported-cap-replay.json`. [Original complete price-representative reduction](https://github.com/tharunekam/math-work/commit/26f7d9052e119e49bcc571f22cf4a3a3ab1aa181) · [Original signed price certificates](https://github.com/tharunekam/math-work/commit/563f9ef25b6b3b2440f8068a8905ad0a952ad117)
