# High multiplicity in every large initial segment

For an integer upper bound (X), set `L = Nat.log2 X`. The exact claim in
`ExactPrefixDensity.lean` is that for (L\ge13000) there is a duplicate-free list
of inputs in ((300,X]) of cardinality at least (X/(20\cdot2^{43}L)).
Every input in that list has more than (L/258000) pairwise different odd
prime summands. Each displayed witness has (s,t>L/43), an odd (F_s), and
(p+F_s+F_t^2=n).

At the scale (m=42N+44), take all odd primes through (2^m). Their count
(P) satisfies (2^m\le5mP) by the previously kernel-verified elementary
binomial prime-counting theorem. The checked periodic grid of period three
and seed indices one and zero produces exactly (N^2) distinct shifts
(F_s+F_t^2\le2^m). Both indices exceed (N), and (s=1\pmod 3)
ensures (F_s) is odd. Every shift paired with each allowed prime provides
one witness in the (2^{m+1}+1) integer output bins. A fixed bin contains
at most (N^2) witnesses since a shift determines its prime. Within one
bin, different shifts determine different primes as well.

The exact incidence inequality

\[
(2^{m+1}+1)\lfloor N/3000\rfloor+
\lfloor P/4\rfloor N^2<N^2P
\]

forces more than (P/4) different bins to have more than (N/3000)
different primes each. The lower bound on the inputs follows from both
indices exceeding 301 and (F_s\ge s) there. Set
(N=\lfloor(L-45)/42\rfloor). Then (m+1\le L<m+43), hence
(2^{m+1}\le X<2^{43}2^m). These bounds give the three constants in
the statement. The result uses only the official pinned Mathlib and the
previously proved W47 elementary prime supply. The arithmetic-progression
prime number theorem concerns the separate supported-window assertion.

All statements use the ordinary Fibonacci numbers (F_0=0,F_1=1).
The universal A154258 assertion for every integer above 300 is open.
