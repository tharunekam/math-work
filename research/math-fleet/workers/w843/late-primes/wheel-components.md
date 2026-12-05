# One-prime bounds from consecutive forbidden row indices

Let G = Y(z)+1 and let p be the only added prime, with z ≥ 5. If G < 6p, the diameter of all old surviving sites inside any interval covered at the new cutoff is at most 16p. Consequently Y(x)+1 ≤ 2G+16p.

Two old survivors in the new interval differ by a multiple of 2p. Starting at an old survivor u, write candidate sites as u+2pt. In row-index coordinates, the old primes 3 and 5 each omit a class. Within the next nine indices there are two consecutive forbidden indices j,j+1. The 960 admissible combinations of starting residue, invertible row stride and omitted classes modulo 15 are checked independently. If the surviving sites could extend past the eighth row index, they would have to reach past both forbidden indices. The open interval between indices j−1 and j+2 contains no possible survivor. It has length 6p−1, contradicting the old gap bound. An old survivor within G of each endpoint gives the stated bound on Y.

The generic lemma in WheelComponent.lean replaces 2p, two consecutive forbidden rows, and diameter eight by an arbitrary positive stride, block length, and row diameter. It is compatible with additional old primes. A cyclic replay on the smallest sufficient odd primorial for each block length from one to ten computes the maximum span of connected surviving-index components. Only the cases of block lengths one and two are stated as unconditional Lean recurrences here. The numbers for the other eight block lengths are computational data. There are no asymptotic upper-bound conclusions from these finite wheels alone.

Run `node wheel-components.mjs` for the full integer replay. The pinned workflow compiles the sources and prints the axioms of every new theorem. Its result is pending.
