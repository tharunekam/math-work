# Spacetime cancellation and a periodic obstruction

For a rectangle of time height N and even spatial width 2w, let A be the alternating spatial sum of the time counts (100 minus 000). The exact column relation gives
`2 A = D_i − D_{i−2w} − alternate(s_j(start)−s_j(end))`.
All column sums lie between −N and N. Every signed time endpoint difference lies between −2 and 2. It follows that |A| ≤ N+2w. The number of observed word positions is 2wN. This perimeter estimate holds for arbitrary Rule 30 initial configurations and arbitrary temporal start.

For a single black cell at zero, the initial cone gives a sharper exact boundary when 2w ≥ N. The terminal column is entirely white on the half-open time interval [0,N), so its discrepancy equals −N. The corresponding alternating sum, including time endpoints, equals D₀(N)+N. Proving o(N) central discrepancy requires additional cancellation specific to this orbit.

A seven-cell ring supplies an obstruction to replacing the general perimeter bound by o(N) independently of the initial row. Number the cells 0 through 6 and encode cell i by bit i of the row mask. Starting from mask 1 the four successive masks are 1, 67, 100, 63, then 1. Their time sums in columns 0 and 5 have signs +2 and 0, respectively. The per-time values of the width-two signed pattern sum are 0, 0, 1, 0. Accordingly A(4m)=m. The periodic lift to the infinite lattice also has A(N)=N/4 at width N when N=16+28h, because −N≡−2 modulo seven, the time endpoints are identical and both horizontal widths are even. The lifted pattern has infinitely many black initial cells. The period-four example supplies no counterexample to the Wolfram single-seed problem.

A second, direct half-line formula isolates ordinary spatial words. Let Q(t) be the alternating number of black cells in positions 0,−1,−2,…, with positive sign at zero. Let T100(t) and T11(t) be the correspondingly signed numbers of 100 centered at i and 11 starting at i for i≤0. All these sums are finite on the single-seed orbit. For each t, `cell(t,0)−cell(t,1) = Q(t)−Q(t+1)+2 T100(t)−T11(t)`, with black=1. This follows on writing left XOR (middle OR right) in 0/1 arithmetic and summing alternately to the left. The linear terms from middle+right cancel everywhere except at position 1. The attached independent bitwise replay tests this last formula at each of 2,048 times; the formal modules currently target the original balance, its perimeter bound, the cone specialization and the finite-ring obstruction.

No asymptotic relation for the one-seed center has been deduced from these identities.
