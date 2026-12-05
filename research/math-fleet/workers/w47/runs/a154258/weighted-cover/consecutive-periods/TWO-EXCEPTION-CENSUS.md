# A finite inventory for two exceptional Fibonacci periods

Let a finite family of odd primes and individually assigned residues cover all admissible Fibonacci-shift pairs for one input parity. As before, call a characteristic exceptional if its normalized Fibonacci period \(d=T/\gcd(T,6)\) is divisible by \(4q\) for an odd prime \(q\), or by two distinct odd primes. If there are exactly two exceptional characteristics, the following necessary order bounds hold, independent of the number and size of the regular background characteristics:
\[
 \min(d_1,d_2)\le3\,780,\qquad \max(d_1,d_2)\le16\,588\,800 .
\]
The full list of surviving unordered normalized-period pairs has 5,154 entries. Each pair is a candidate that passes specified necessary tests. None is asserted to be an actual covering.

| Seventh primary part | Candidate pairs | Largest smaller order | Largest larger order |
|---|---:|---:|---:|
| Absent in both | 3,281 | 1,920 | 16,588,800 |
| Exactly 7 in both | 1,873 | 3,780 | 11,612,160 |

## Stronger three- and five-primary bounds

On every admissible mod-six phase the regular \(3^j,2\cdot3^j\) tower leaves at least \(790803208866154725797/2^{72}>0.1674590\) of its index-pair coordinate, while the five-primary tower leaves at least \(771633350363694065568/2^{72}>0.1633997\). The seven-primary fraction already exceeds \(0.351788\); the dyadic fraction averaged over the 16 phases per parity exceeds \(0.128864\).

In the ternary proof a 45-digit residual factor at true period 2916, previously conservatively charged as four possible large primes, has a norm-one \(n+1\) certificate with trace 5. Its four certified factors of \(n+1\) include \(2364733540764495513965157425968793117\). The verifier checks the quadratic powering and norm conditions and all subsidiary prime certificates. It replaces the four charges by the measured exact 36-phase fiber maximum. Two earlier certified primes at period 8748 are also repriced from finite grids. At the existing layers \(6\le j\le10\), an exact progression sieve checks the still-unresolved primitive parts through \(2^{38}\) or \(2^{40}\). The prime-size cutoffs and conservative quotas at every unchanged layer remain in force.

In the quinary proof the 29 certified or previously recognized characteristics at layers 4 and 5 are repriced with rigorous \(2^{17}\)-bin histograms. A phase is compressed only when its sorted low-bit lists match exactly. Each target residue has integer representatives in two bins separated by \(p\); their summed populations bound the true fiber. Six remaining finite primitive strata are rescanned through \(2^{38}\). All possible primes of these orders satisfy \(p=1\bmod T\), since the nonsplit candidate would be \(-1\bmod5\) and thus split. Each still-unfactored piece is charged using its actual size and new lower bound. Middle layers \(6\le j\le15\) are independently rescreened through several million steps per order, with the established primitive-quotient size estimate. The new charge replaces an earlier charge only when smaller.

A shared ternary exponent at least 3 would cost at most \(4/27\) for the two exceptions combined, below the new three-primary survival. An exponent difference at least 4 costs at most \(2/81\) in the private high digits. Trimming that much still leaves more than the previous certified single-exception ternary threshold. Thus the smaller exponent is at most 2 and the difference is at most 3. At five the corresponding comparisons are \(4/25<s_5\) and \(s_5-2/25>s_5^{\mathrm{old}}-1/40\). The latter was explicitly checked in the one-coordinate stability replay. The smaller five-primary exponent is at most 1 and the difference at most 1. Together with the dyadic private-digit bound and seventh-primary theorem, each normalized order divides \(2^{14}3^5 5^2 7=696\,729\,600\).

## Private high digits and joint density

The following argument applies to any number of exceptional characteristics. Suppose each exception \(i\) has an assigned coordinate \(q_i\), different for each exception, such that its ordinary-coordinate exponent exceeds the maximum exponent of every other exceptional characteristic there by \(g_i>0\). If \(2/q_i^{g_i}<s_{q_i}\) for every assigned coordinate, the family cannot cover. Choose a common mod-six phase of adequate binary survival. Each regular \(q_i\)-tower has a coarse fiber (both index digits fixed up to the maximum other exponent) on which its high-digit surviving fraction exceeds \(2/q_i^{g_i}\), by averaging. Fix all these coarse fibers and regular survivors at the other coordinates. The still-free high digits at \(q_i\) affect only exception \(i\), so the final choices can be made independently. In each conditional fiber the fixed shift equation has at most two ordinary Binet roots for every squared index. This yields a simultaneous escape.

More generally, vary all coordinates in a subset \(J\) of the four primary bases, fixing the other regular survivors on a suitable phase. Let \(H_i\) be the product of the ordinary coordinate orders on \(J\) for exception \(i\), with the binary exponent reduced by one and cut off at zero. A universe of surviving regular mass at least \(\prod_{q\in J}s_q\) is available. A single exceptional fiber costs at most
\[
 \min\!\left(1,\,2/H_i,\,
   \max\{C H_i^{-4/3},48/p_i\}\right),\quad
 C^3=\begin{cases}3456&\text{when }H_i\text{ is even},\\864&\text{otherwise}.\end{cases}
\]
For \(H_i=1\) use cost 1. The constants come from the equal-order and order-ratio-two Binet coset estimates already proved for the same irreducible curve. The characteristic lower bound used at known \(d_i\) is \(T_{\min}+1\) if \(d_i\) is odd and \(T_{\min}/2-1\) otherwise, where \(T_{\min}=6d_i\) if \(3\mid d_i\) and \(2d_i\) otherwise. In the odd case \(T_i\) has precisely one binary digit and the characteristic must split, giving \(T_i\mid p_i-1\); in the even case the split/nonsplit period restrictions give the stated weaker bound. Whenever the sum of both upper costs is smaller than the regular mass, the order pair is impossible.

## Two colors on the product of independent coordinates

For each coordinate shared by both exceptions, take the smaller ordinary exponent in the two characteristics. On a phase of adequate binary survival, the independently surviving states have at least \(\lceil s_q h^2\rceil\) projected pairs at odd order \(h\). In the binary coordinate of order \(h\ge2\), at least \(\lceil s_2 h^2/2\rceil\) are distinct in the raw pair reduced modulo \(h,h/2\). Selecting one lift for each such lower-level pair gives simultaneous injective projections into the two characteristic tori. The embeddings may be in different fields. Products across distinct primary coordinates remain injective in each field because their orders are coprime.

Split the shared coordinate bases into two nonempty blocks supplying sets of \(u,v\) independent assignments. Fix the remaining digits at any regular survivors. Under the assumption of coverage color each of the \(uv\) products by one exception which hits it, choosing either color in a tie. For a fixed color, two elements of the first block give at most four common points in the second block, unless they translate that exceptional curve to the same curve. This is the four-corner Bézout bound in AT-LEAST-TWO-EXCEPTIONAL.md applied in that color's own field. For a block having only odd coordinate orders no distinct elements are equivalent. In a block also containing the binary coordinate, possible equivalent pairs form a matching for each individual color, since the stabilizer contains at most one nonidentity element and the projection is injective.

Put \(B(u)=\binom{\lfloor u/2\rfloor}{2}+\binom{\lceil u/2\rceil}{2}\). For each of the \(v\) columns there are at least \(B(u)\) monochromatic pairs of first-block elements. If binary is present there are at most \(\lfloor u/2\rfloor\) exceptions from the stabilizing matchings among those pairs, since the two color groups in this column are disjoint. Summing the four-intersection bound for every eligible pair in both colors gives
\[
 v\big(B(u)-{\bf1}_{2\ \mathrm{in\ the\ first\ block}}\lfloor u/2\rfloor\big)
 \le 8\binom{u}{2}.
\]
A strict violation excludes coverage. The calculation also tests the opposite block orientation. It may take arbitrary subsets of up to 128 assignments per block, so all numerical pair counts used by the native integer arithmetic are exact.

## Deterministic inventory

There are 509 individual genuinely exceptional normalized-divisor candidates in the initial exponent box and 129,795 unordered pairs, including equal normalized periods of different primes. Testing the necessary conditions in a fixed order removes 64,588 pairs for mismatched seventh coordinates, 52,572 for the one-coordinate and private-exponent bounds, 1,164 from independent private choices, 5,276 from a joint conditional density inequality, and 1,041 from the two-color intersection bound. The rest are the 5,154 pairs reported above. The rejection categories depend on the test order; their union does not.

Run `node two-exception-census.mjs at-least-two-exceptional.json two-exceptions-three.json two-exceptions-five.json two-exceptions-seven.json`. The two new tower replays are `two-exceptions-three.mjs` and `two-exceptions-five.mjs`; each has its full command on the first line. This calculation constrains two exceptional orders and the finite-support cover problem. It does not assert prime representations for all integers in the original conjecture.
