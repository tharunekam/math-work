# Exact bilateral pinned coincidence by radial interpolation

For common-norm Gaussian angular words z_w with N(z_w)=Q, use A={s_w z_w} and B=-A. Fix w=0 and distinct targets i,j. Choose positive integer a,b with a≠b and let

    c/s = Q(b²-a²) / [2(a Re(z_0 conj(z_i))-b Re(z_0 conj(z_j)))].

Whenever the ratio is positive, reduce it to positive integers c,s, and set s_0=c, s_i=as, s_j=bs. Expansion of the squared norms proves |c z_0+as z_i|²=|c z_0+bs z_j|² exactly. The remaining angular words have scalar 1. Unique Gaussian factorization proves A and B disjoint and each has exactly 2^g points. The same pinned coincidence holds in both colors. This is a constructive way of crossing the powered valuation threshold, not a generic erasure candidate.

The control swaps the two target scalars, retaining antipodal symmetry, angular set, radial multiset and maximal squared radius. The exact script tests at most 50 smallest maximum-scalar candidates per parameter pair; it evaluates EVERY mixed distance in both masks, reporting the best palette improvement (not a global optimum). It rejects accidental absence of the designated pinned collision and radius mismatch. No asymptotic bound, prime mass, primitive-spectrum or subperiod claim. These new results have not received a separate computational replay. The interpolation only forces a pair, not large fibers. Same-worker research only.
