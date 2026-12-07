# Sparse halves at minimum degree 333/1000 on every image of Vega16

For every finite simple graph H admitting a homomorphism to the original sixteen-site Vega graph, minimum degree at least **333n/1000** guarantees a set of exactly ⌊n/2⌋ vertices spanning at most n²/50 edges. Equivalently, the sufficient loss below one third in this host is **1/3000**. For positive real vertex weights the same conclusion holds for a fractional half when each occupied vertex has neighbor mass at least 333/1000 of the total mass.

On all 108 supports outside the unrestricted Vega13, Andrásfai and Bispo map domains, the normalized upper bound is the strict **99,999/5,000,000**. Equality in the overall bound is characterized by balanced complete five-cycle blow-ups on the 65,420 rigid support masks. The eight Bispo-only masks carry the established unrestricted weak bound. The separate [degree-variation theorem](An-explicit-degree-loss-on-Vega16.md) gives the full equality characterization on every support for degree loss up to 1/2,000,000.

The 108 supports form 39 orbits under four physical automorphisms. The [direct certificate](direct-333-1000.json) prices the closed minimum-neighborhood polytopes for these representatives. In eight cases we also impose α ≤ 41/100, using the independent-set estimate for the complementary range. There are 27 nonempty polytopes in this calculation. Across them there are 16,399 primitive generator incidences, 150 greedy orders, 130 nonnegative square terms and **10,588,893 exact mixed inequalities**, counting diagonal entries.

Each physical order gives a feasible half on every generator. Interpolate these endpoint halves over any convex decomposition of the capacities and take a lottery with the recorded positive integer tickets. Every signed correction is a nonnegative multiple of a square in the interpolation coefficients. The certificate stores the needed integer coordinate values compactly by reference to the one-third source directions. The assigned labels may be arbitrary for purposes of the proof. The verifier checks their complete corrected cost matrix on the new 333/1000 polytope.

For clarity, let Sᵢ be primitive mass, R the ticket sum, tᵣ the tickets, yᵢᵣ the doubled half, and aₗ/10¹³ the square coefficient with direction dₗᵢ. Every unordered generator pair satisfies

$$
\frac{25\sum_r t_r y_{ir}^{\mathsf T}A y_{jr}}{4R S_i S_j}
+\sum_l \frac{a_l}{10^{13}}d_{li}d_{lj}
\le \frac{99,999}{100,000}.
$$

Averaging over two independent interpolation coefficients turns the second term into a sum of nonnegative squares, so one actual half has at most the asserted cost. When α > 41/100 the independent-set estimate gives the still smaller upper bound 369/20,000, or zero if α ≥ 1/2. The remaining support masks and transfer to genuine vertex sets use the physical homomorphisms and rounding in the [closed census proof](An-explicit-degree-loss-on-Vega16.md).

Run `python3 replay-direct.py` with NumPy and a C++20 compiler. The replay builds the degree and independence inequalities from the actual graph, regenerates every primitive list, checks its digest, and verifies every physical half and every corrected mixed inequality using exact integer comparisons. The code bounds masses, coefficients and ticket counts before its signed 128-bit calculations.
