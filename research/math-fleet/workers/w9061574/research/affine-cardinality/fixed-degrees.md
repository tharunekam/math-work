# Fixed odd-degree obstruction for 3, 7 and 35

A finite prime-divisor cover of all exponent pairs, assisted by the full algebraic grid for the specified degree, needs at least the following number of distinct primes.

| Degree D | Largest cardinality excluded | Minimum | Worst upper bound minus target, in units of 10^-9 |
| --- | --- | --- | --- |
| 3 | 90 | 91 | -5044460 |
| 7 | 135 | 136 | -13607391 |
| 35 | 120 | 121 | -24164229 |

All 96 normalized phase lists were excluded. The all-period prime census, affine fiber bounds, unknown-order tail, and peeling proof are the ones in [README.md](README.md). From this directory run `node affine_barrier.mjs --odd-degrees | diff -u fixed-degree-receipt.json -`. Omitting the option replays the original general pure/hybrid results as before.

For each odd prime divisor q of D, the algebraic factorization covers the single exponent point (0,0) modulo q. The core normalization may translate this point, so we bound the worst translation by counting all q² possibilities inside the surviving core cosets. For 3 and 5, the code averages exactly over the kernel offsets of the core lattice to get the sizes of these q² cells. Its worst surviving fraction is a uniform lower bound for the fraction the ordinary prime fibers must still cover. The independent extension conditions have indices coprime to 3 and 5. The code asserts that the core index and all extension indices are coprime to 7, so the 7-grid always removes exactly 1/49. For D=35 the 5-grid survival bound and the 48/49 factor multiply by CRT. The targets are rounded down and all cover capacities rounded up.

No Sophie Germain class occurs in these three degrees. Every prime q, including 2, is available for the necessary peeling test in the code. To see the effect of the q-grid on the test, reduce the common torus period by one power of q. On each q-by-q fiber of the projection, a prime with maximum q-adic index covers a line of q points or misses the fiber. Other prime rows and other algebraic grids are constant on the fiber. If valuation one is being removed and q divides D, its algebraic grid contributes at most one further point. With fewer than q highest-index prime rows, the maximum is q(q-1)+1<q². Thus such rows may be removed in a minimal simultaneous cover. If q does not divide D even this extra point is absent. No root witness is asserted.
