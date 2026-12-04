# Independent review of the class-7 covering certificate

I reviewed the following frozen inputs and made no changes to either.

| Input | SHA-256 |
| --- | --- |
| [covering-height.md](covering-height.md) | `198e64b693946d0b224e9bffe47929ce387863551db93040b6e7b3280a5f8d82` |
| [verify_covering_height.py](verify_covering_height.py) | `c454f38ea1f2d7c7dcf5a3e147bcb756da31bdf7ab03627a32ac3a39ed25bc41` |

**Verdict.** The 58-bit lower bound on the tail prime cost, the cubic bound under its coset and size hypotheses, and the short-order necessity follow as stated. I replayed the supplied checker successfully. I also recomputed the certificate separately with SymPy integer factorization, direct residue histograms and the fractional dual inequalities. Both routes returned 310 offsets, 42,711 positive differences, 13,539 inert collision primes greater than 3, and 33 potentially advantageous tail primes. The minimum over all 2,079 core residue triples was exactly 58, attained at $(7,5,7)$ with 46 surviving offsets.

## Finite certificate

The three shapes exhaust the allowed square residues for $n=7\bmod8$. The generator starts both exponents at zero, includes the upper cutoff and deduplicates numerical offsets. If a prime divides two residuals it divides their nonzero offset difference. The trial primes run through the square root of the largest difference. Complete stripping of each divisor and the final prime remainder therefore capture every prime with a possible collision. All other tail primes have capacity at most one. The core test retains only valuations zero or two at 3 and grants every divisibility hit at 7 and 11. It can discard additional offsets that the proposed core does not in fact cover, which weakens the lower bound in the permitted direction.

Each chosen tail prime costs $c_q=\lfloor\log_2 q\rfloor$ and can cover at most the largest surviving residue population $w_q$. A residue class of original population at most $c_q/2$ cannot exceed that rate after restriction. Allowing fractional purchases and unlimited capacity at rate $1/2$ enlarges the feasible set, so its minimum cost lower-bounds every actual cover. For an independent calculation I maximized $(m|U|-\sum_q\max(0,mw_q-lc_q))/l$ over slopes $l/m$ equal to $1/2$ or a retained ratio $w_q/c_q$. This uses exact integer arithmetic before the final fraction and reproduces the greedy minimum.

## Bounds with a surviving exponent coset

With $g=\log Q$, the stated size hypothesis ensures $b_0\log9\le g/2$ and $Q\ge4$. The interval for $b$ has at least $(g/2-\log2)/(L\log9)-1\ge g/(4L\log9)$ points. The interval starting at $d_0$ has at least $(g/2-d_0\log25)/(L\log25)\ge g/(4L\log25)$ points. Each offset is at most $Q/2+\sqrt Q\le Q$. The intervals $[9^b,2\cdot9^b]$ are disjoint as $b$ runs along the progression. Each distinct offset therefore needs a separate prime of size at least $Q$ if the remaining primes all meet that threshold. Positivity at $Q=n$ follows from the different residues of $s$ and $n$ modulo 8. Multiplication by $g$ gives the claimed constant $1/(16L^2\log9\log25)$ and the stated cube-root consequence for $\log M$.

For a $t$ by $t$ rectangle, a fixed row has at most $1+t/h_q$ hits and a fixed column at most $1+t/j_q$ hits. Taking the smaller bound and summing over primes gives $\sum 1/\max(h_q,j_q)\ge1-k/t$. If $t\ge2k$, one prime must have both orders at most $2k$. If each prime is injective in one direction, each hits at most $t$ cells, already impossible for $t>k$. Repeated numerical offsets do not invalidate these upper bounds on cells. For fixed coset parameters the largest permitted $t$ is $\log n/(L\log25)+O(1)$, and the factorial estimate under the compact product budget gives $k/t\to0$.

**Scope.** For $n>2^{38}$ an actual cover of the test offsets must have tail prime product at least $2^{58}$. A direct CRT certificate with $8\prod q^2\mid M$ must then have $M\ge2^{119}$. Only after imposing $M\le n$ does this exclude such a certificate on $2^{38}<n<2^{119}$. An integer may be smaller than the product of the squared primes obstructing its residuals. The certificate supplies no extension of the verified numerical range of Sun's conjecture.
