# Exact residual hulls after the 84,202-factor extension

None of the 25 remaining 720-stripe cells can be completed by adding a **single fresh prime**, whatever its size or assigned multiplier residue. The result applies both to the 1,431-factor ordinary progression and to its 84,202-factor conditional extension. The same affine lattice describes the hull of the survivors in each case.

Run `python3 stripe_720_postsieve_hulls.py` and `python3 stripe_720_conditional_pencils.py` in this directory. The first script checks 79 actual uncovered exponent pairs and the full integer gcd for every lattice shape. The second certifies the projected character counts for every cell of the extension.

## Recovering every old hull

For each cell the previously verified hierarchy places every survivor in coordinates

$$
(k,l)=(k_0+B u+C v,\ l_0+D v).
$$

The attached certificate gives the period `P` of the active old tests in these local coordinates and lists three or four actually uncovered points `(u,v)`. The verifier tests the true monomial at each point against the whole old multiplier modulus. It also checks the logarithm identities and exact order of every listed generator, so the finite tests are equivalent to divisibility by the corresponding primes.

Let `H` be the integer span of differences of actual survivors in the local coordinates. Translating any listed witness by `P` along either coordinate keeps it uncovered, so `Pℤ²⊆H`. For the listed witnesses the gcd of `P` and all two-by-two difference determinants is one. For each determinant, both coordinate-axis multiples by that determinant lie in the span of its two input vectors. Bézout therefore implies `H=ℤ²`. This proves that the affine hull actually equals the entire displayed source lattice in each of the 25 cells; the original bounds from the 260-factor sieve are attained even after the additional 1,171 factors and the deep refinement.

The points were found by changing one primary coordinate of a known witness at a time while leaving every old row unsatisfied. The final certificate only uses the resulting points, modular powers and determinants. It does not require replaying the search.

## Preservation by the conditional pencils

A cell's change of coordinates from its local lattice to `((k−267)/288,l/720)` has determinant `(B/288)(D/720)`. Its prime factors all divide the old period bound `L`, as checked. The change is invertible at every new coordinate prime `q∤L`. In a fixed cell the conditional rows at `q` form a pencil leaving at least **32 distinct directions** unused, the minimum over all 25 cells and 50,404 coordinates. If the pencil is nonempty, each unused line, except for the common center, survives. Two such lines suffice to span the full affine plane over `F_q`: there are at least two points on each punctured line since `q≥41`, so their differences give both directions. An empty pencil leaves the entire plane.

By CRT every old survivor lifts to the extended survivor set with arbitrary permitted coordinates modulo all the new primes. Thus its difference span still surjects onto the old period group and onto each new prime-coordinate group. These primary groups have coprime orders, so the span is the whole product; multiples of the joint period already give both coordinate-axis translations. The integer affine hull is preserved. The same proof applies to further independent pencils as long as their allowed points affinely span every new local plane.

## No single additional prime closes a cell

Suppose a fresh prime `p` divided all the remaining terms of a cell for some multiplier residue. That residue must be a unit. The ratios `2^(k−k')3^(l−l')` would then all equal one modulo `p`. Negative exponents are legitimate in the unit group, since 2 and 3 already belong to the old modulus. The full difference span forces both generating monomials to equal one. Hence

$$
p\mid\gcd(2^B-1,\ 2^C3^D-1).
$$

Only seven shapes arise across the 25 cells. The code recomputes each complete integer gcd and removes factors shared with the old CRT modulus until coprime. The residual is one in every case. This excludes any single-prime completion without a bound on the prime. Multiple interacting new factors and ordinary phase reassignment remain available.
