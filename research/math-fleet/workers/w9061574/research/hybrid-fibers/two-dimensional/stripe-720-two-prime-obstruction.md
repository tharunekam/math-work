# Two arbitrary fresh primes cannot close any of the 25 residual cells

Fix the old multiplier phases at the 1,431 baseline primes and any one of the 25 recorded affine cells. Even with both new primes and their phases chosen specifically for this one cell, two fresh ordinary divisors cannot cover all its surviving points. The conclusion also holds after all 84,202 centered and phase-dependent pencil primes have been imposed. This is a restriction on finite ordinary-prime covering of this specific progression. The open Erdős 203 theorem and the existence of covers with three or more further primes remain undecided by this result.

## Why nonperiodic candidates can be discarded

Use source coordinates $(u,v)$ with exponents $k+B u+C v,l+D v$, and let $P$ denote the old scalar period. All 25 values of $P$ are even. Fix any fresh prime $p>3$. Its varying multiplicative factor is the character $χ(u,v)=(2^B)^u(2^C3^D)^v$ in the cyclic multiplicative group modulo $p$, written on integer coordinates. A candidate phase covers one character fibre, possibly empty. If the full image order is $d$, the image on translations by $P$ in both directions has order $e=d/\gcd(d,P)$. On each surviving residue pair modulo $P$, its covered fraction is either zero or $1/e$. Densities here are exact uniform counts on a common finite torus, and each residue pair has nonnegative representatives.

If exactly one of two candidates has $e>1$, the other prime would have to hit every surviving residue pair. If both have $e>1$, a union with density one on a surviving residue pair requires both indices to be two and both character fibres to be nonempty there. For both candidates and all surviving points $x,y$, their character ratio $χ(x)/χ(y)$ then belongs to the image on translations by $P$, a group of order two. The differences of the surviving points together with $P$-translations generate the full integer lattice. The certificate verifies this using its nine points in each cell and the gcd of their determinant minors. Consequently $χ^2$ is trivial on the full lattice, so $d$ divides two. Since $P$ is even, the resulting index $e$ equals one, a contradiction. Thus it suffices to exclude two candidates with $d$ dividing $P$. This case includes a single candidate by repeating its fibre.

## Exhaustive two-colour certificate

For each cell the JSON lists nine explicit old surviving points in source coordinates. Assign each point to one of the two proposed primes that covers it, breaking any ties arbitrarily. After identifying colour swaps, there are exactly 256 assignments per cell.

For a colour class $S$, put $h(S)=\gcd(P,\det(x-y,z-y): x,y,z\in S)$, with the gcd equal to $P$ when fewer than three points are present. It is enough to use a fixed member as $y$, since the other minors are integer linear combinations of those. If a periodic prime covers $S$, all its differences belong to the character kernel, a lattice of index $d$. All their two-by-two determinants are divisible by $d$, as is $P$. Hence $d\mid h(S)$. The prime must therefore divide the complete integer
$$
G_h=\gcd(2^{Bh}-1,(2^C3^D)^h-1).
$$
For both colours to have fresh prime divisors, this is necessary also for the one whose $h$ is smaller. The verifier computes every such smaller $h$ and checks that the associated integer gcd has no prime factor outside the old modulus. The identity $G_h\mid G_j$ when $h\mid j$ reduces the number of large gcds. All 6,400 colourings are covered without a size bound on the two proposed primes.

## Transport to the 84,202-prime extension

Each fresh primary coordinate $q$ in the conditional-pencil certificate is coprime to the old period. The old source has invertible change of coordinates over the field with $q$ elements. With old residues fixed, the pencil survivor set there contains at least 32 missing directions through its center, with $q-1$ surviving points per direction. All such $q$ exceed 32, so this is strictly larger than two lines of $q$ points each.

Given two further candidate primes, set aside every candidate whose image order $d$ contains any of these primary coordinates, assigning it to one such $q$. The remaining candidates cover less than the full old cell by the previous result, so choose a missing old point. Preserve it modulo its old period and the orders of all those remaining candidates. At each new coordinate choose a pencil survivor outside the at most two assigned affine lines. Divisibility by a candidate assigned to $q$ requires membership in its line modulo $q$, even when the candidate order contains higher powers of $q$. CRT combines these independent choices into nonnegative coordinates. Thus the enhanced cell still contains a point missed by both candidates.

## Reproduction

From this directory run `python3 stripe_720_two_prime_obstruction.py`. Its inputs include the checked baseline, the post-sieve hulls, and the phase-dependent pencil certificate. Run `python3 stripe_720_conditional_pencils.py` to independently replay the bound of 32 unused directions. All new evidence here consists of exact integer mathematics and an executable finite certificate.
