# Natural band order minimizes the permanent at orders 58, 59 and 60

For n in {58,59,60}, let D_ij=|i−j| and A_ij=f(|i−j|), where f fixes zero and permutes the positive distances. Write L=Σ_d(f(d)−d)² and q=L/n². Every such permutation satisfies log(per A/per D)≥q/256. The identity is consequently the unique minimizer.

Because Σ(f(d)−d)=0, the displacement L is even. Every positive L=2,4,…,76 is covered by its own local capacity and cofactor calculation, with a certified interval for the stochastic variance. The direct estimate then uses a joint assignment lower for the capacity and the positive second-trace contribution. Its cells start at L=78 and cover every subsequent even energy up to the last direct L in the table.

| Order | Certified natural normalized upper | Smallest adjusted direct lower | Smallest local slope margin | Last direct L |
| --- | --- | --- | --- | --- |
| 58 | 1.192944595393 | 1.1929753 | .032039 | 164 |
| 59 | 1.192909868728 | 1.1930522 | .178310 | 186 |
| 60 | 1.192876480946 | 1.1938402 | .322310 | 194 |

At order 58 and L=78 the direct lower clears the natural normalized upper by .000030704607. The next possible energy after 164 is 166, and 166/58²>.049. The additional order-58 reflection cut covers [.049,.054] with adjusted lower at least 1.1943165. For both other orders the next possible energy after the last direct L has q≥.054. The six common reflection shelves cover [.054,.126] with adjusted lower at least 1.1950928. The static capacity estimates cover q≥.126. The computed cells cover permutations with any number of moved bands at the stated orders.

The scaling adjoint moves the first-order dependence on the unknown scale into a lag functional of f. A signed Frobenius cross estimate uses the actual increments of the natural lag vectors to relate raw and stochastic energy. The second-moment assignment prices both the capacity and a positive term in the permanent expansion at the same permutation. The derivations are in natural-adjoint-schatten.md, correlated-raw-variance.md and joint-capacity-second.md.

Run `node cutoff-58-60.js` in the W853 asymptotic directory. An optional argument 58, 59 or 60 restricts the result to one order. The checker regenerates the relevant natural Schur powers, all centered projections and all four raw second-moment caps on the actual order range. It then checks the exact inequality at every displacement and every variance interval. The calibration audit details the finite inputs and validates the common natural scale enclosure directly from integer row sums and overlaps.
