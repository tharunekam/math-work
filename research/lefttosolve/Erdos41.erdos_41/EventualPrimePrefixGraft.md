# A quadratic-size prime bound for eventual cubic prefix transplantation

For a finite normalized m-site B₃ prefix P through M≥1, there exists an odd prime p=O(m² log(2M+2)) depending only on P such that every infinite B₃ source A supplies an extension by a single affine copy of a cofinite subsequence of A, with multiplier p. If the source has limsup a_i/i³=C, the resulting rooted extension has limsup at most pC. The bound is for the eventual cost; the cofinite subsequence in this argument may delete more than m sites. The [uniform all-rank estimate](PrimeModulusCanonicalStabilization.md) uses a larger prime to control that deletion count.

Set H=m(m+1)/2 and S=2P, using unordered pairs with repetition. Choose p>H+m+2 with all old residues distinct. Such a prime exists by the elementary summatory-prime estimate in the cited note: primes p≤H+m+2 and those dividing an old nonzero difference have total log weight at most (H+m+2)log(H+m+2)+C(m,2)log(2M+2). Then choose a residue s outside P and (1/2)S and take r≡s modulo p, 3M<r≤3M+p.

The old sites together with the numbers r+p a, a∈A, can have only the following possible mixed triple collisions.

* One tail entry on each side requires a nonzero source difference (v−w)/p, v,w∈S. Every positive target has at most one realization in a B₂ set. Delete one endpoint of each realized target, at most C(H,2) deletions.
* One tail entry versus two requires x+y−z=(v−b−r)/p for v∈S, b∈P and source sites x,y,z. This signed target is negative, because v≤2M<r. Hence z is different from both x and y. For an uncancelled signed target the positive pair and the negative site are uniquely determined by B₃. Indeed x+y−z=x′+y′−z′ gives equality of {x,y,z′} and {x′,y′,z}; since z differs from x,y it follows that z=z′ and then {x,y}={x′,y′}. Delete z whenever such an integral target is realized. This costs at most Hm additional deletions.

All zero-versus-positive tail counts are already excluded by r>3M. One versus three is excluded because 2s is not an old pair sum modulo p. Two versus three is excluded because s is not an old residue. On two-versus-two the old sites coincide by residue injectivity, and the source pair is unique by B₂. Three versus three reduces to the source B₃ condition. Old-only sums are unique in P.

These finite deletions leave a cofinite T⊂A for which P∪(r+pT) is B₃. If t_i is the ith surviving term, its old index lies between i and i+C(H,2)+Hm, so limsup t_i/i³=C. Translation by r and the fixed rank offset m do not affect the limiting factor p.

For an ordinary greedy length-m prefix the polynomial bound on its largest term makes the eventual multiplier O(m² log(2m)). More generally, the same clipped root and tail admit an explicit all-rank bound after rank m+C(H,2)+Hm, since beyond this rank the removed-index overhead is at most a fixed factor of the rank. An additional advantage of the construction is that it changes only finitely many source sites before taking the affine image.
