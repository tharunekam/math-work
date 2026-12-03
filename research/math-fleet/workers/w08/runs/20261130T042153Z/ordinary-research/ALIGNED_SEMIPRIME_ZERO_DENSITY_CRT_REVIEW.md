# Independent review: paid semiprime branch density

**PASS — ordinary mathematical review; no Lean claim.**

The reviewed source is `ALIGNED_SEMIPRIME_ZERO_DENSITY.md`, SHA256
`1046d834e06442fe46f1e391bfd3366e88be3d6d26a7e831fdf0325493ad27d3`.
The source was not changed.

The first window term supplies the entire counting restriction: payment at the
larger prime in `N=pq` forces `q<2p`, hence both component primes are below
`sqrt(2X)` for endpoints at most `X`. This gives the stated injection into
unordered prime pairs. The fixed-primorial estimate and finite Euler-product
bound prove primes have density zero, with the limits taken in the correct
order: fix `K`, let the height grow, then let `K` grow. The finite-height square
expansion and the deduction of relative density zero for every fixed modulus
are correct.

The conclusion is scoped to the paid simultaneous-semiprime branch. It neither
counts all successful windows nor rules out infinitely many semiprime endpoints.
A further distinction matters for the earlier governor-transfer comparison:
zero density alone does not prevent domination of an error `O(X^theta)` with
`theta<1`; a count `X/(log X)^A` would still dominate that error. The frozen note
correctly limits its obstruction to an argument requiring positive constant
density, so this is a clarification rather than a correction.
