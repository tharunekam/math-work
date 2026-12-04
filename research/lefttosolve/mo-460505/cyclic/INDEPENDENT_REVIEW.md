# Independent review of the cyclic 133-point exclusion

This review concerns the exact files and SHA-256 values in `REVIEW_RECEIPT.json`. It checks the mathematical reduction and the enumeration code, and independently replays all terminal closure witnesses. It does not certify the original unrestricted geometry existence problem or claim an upstream acceptance.

## Mathematical coverage

The translation action on lines and planes is free because a nonidentity translation has cycles of length 7, 19 or 133, whereas lines and planes have sizes 3 and 13. The six ordered differences of a line are distinct: a repeated displacement would make two different translates share the same point pair. The partition of the 132 nonzero displacements by the 22 line orbits follows.

For a fixed line representative A, write F for the shifts whose translates lie in P. If d=b-a is an ordered difference in A, the equality P intersect (P+d) = b+F follows in both directions by uniqueness of the line through a pair and closure of P. The translated plane is distinct from P. Thus F has size 0, 1 or 3, and in the last case is itself a line. This justifies the search's difference-multiplicity filter, including the exclusion of multiplicity two.

The characteristic-two argument excludes exactly the remaining possibility t=2. Reducing displacement multiplicities modulo 19 sums seven odd numbers at each residue, also at zero because its original multiplicity is 13. The product polynomial is therefore the all-ones polynomial. The identity 2^9=-1 modulo 19 identifies the second factor with a Frobenius power of the first. The multiplicative order is 18: the two displayed powers exclude every proper divisor of 18. Hence the nonzero polynomial U of degree at most 18 must be the nineteenth cyclotomic polynomial. Nineteen odd occupied residue classes cannot come from thirteen points.

The involution on repeated line types is valid. For different paired types, equality of two sums in A+F would identify nonzero differences from two disjoint difference sets, so the nine grid points are distinct. For a type paired with itself, distinctness of the six points in A+A+u follows from the absence of a repeated ordered difference. Their midpoint equations are the stated necessary equations.

For each of the 22 line types there is exactly one plane orbit containing its self-paired configuration: two distinct translates meeting at a+b generate its unique plane, and multiplicity three forces the third translate. Therefore the self-paired counts over the eleven plane orbits sum to 22. Either one count is at least three, or every count is two. In the latter case t is at least three and the remaining repeated types pair into a distinct-type grid. The three selected configurations have disjoint line sets. These are precisely the two configuration classes enumerated by the generator.

## Enumeration and normalization

The input uses the two classified STS(13) isomorphism types. The classification and the two types' orders of automorphism groups are also described in Marco Pavone's primary paper, [A visual representation of the Steiner triple systems of order 13](https://iris.unipa.it/retrieve/674a8990-dc17-457f-b6b2-f2261c09ebde/Picture%20STS%2813%29_2023_01_05.pdf). The supplied classification-data digest is pinned. The generator validates all 78 point pairs and every permutation used for orbit reduction. Completeness of the automorphism list is unnecessary for soundness: any validated subgroup gives a valid reduction.

The configuration dictionary puts the 260 diagonal triples before the 13 grids. The loop over two diagonal indices and a larger third index covers every unordered three-diagonal choice and every two-diagonal/one-grid choice. Its disjoint-line masks express the property proved above. Automorphisms preserve these two configuration types, so sorting the transported three indices preserves the loop's representation.

Setting the first coordinate to zero is a global translation. Neither field-coordinate vector can vanish: a residue class modulo 19 has only seven points, and a thirteen-point subset of a residue class modulo 7 intersects its translate by 7 in at least seven points. Those translates are distinct planes. Normalizing the first nonzero free coordinate independently over the two fields is therefore valid; the Chinese remainder theorem combines the two scalings into a unit modulo 133. This is relabeling a hypothetical whole cyclic geometry and requires no multiplier automorphism assumption.

I inspected the elimination and free-variable enumeration. The code appends the origin equation, reduces each pivot, eliminates it from every other row, constructs one basis vector per free coordinate, and enumerates every projective vector by its first nonzero free coefficient. The pair masks discard precisely combined coordinate collisions. The oriented-edge test compares the third point of translated lines and allows only the derived multiplicities 0, 1 and 3. There are no further field-level pruning hypotheses in the reviewed C++ source.

## Independent terminal verification

An independent set-based replay checked all 32 records and all 352 witness steps. It also rebuilt every translated known line and checked consistency of the third point assigned to each pair. Every certificate starts from three distinct points, introduces exactly one new point at each step using a forced translated line containing two known points, and finishes with fourteen distinct points. The witness SHA-256 is `3f7674dd57f695d0cf2f76b8e8ab37a47147e09e74e3e2054f22c84ef0560610`.

This contradicts either possible closure of the starting triple: a line has three points, and a noncollinear triangle has thirteen. No selection of the missing global line orbits is needed. The reviewed terminal data therefore excludes every enumerated case. I did not repeat the multi-billion-assignment enumeration; the completeness of its finite loops was inspected, and the owner's separate clean replay logs remain distinct evidence.

## Scope and group consequence

The transitive-group argument is valid conditional on the previously established fixed-point restrictions, odd-order obstruction and w08 self-normalizer theorem. The minimal normal subgroup and centralizer argument produces a normal regular cyclic subgroup of order 133. In the prime-degree action the normal Sylow subgroup is unique, hence characteristic, so its inverse image is normal in the full group. The self-normalizer then forces the full group to be this cyclic subgroup. The new cyclic exclusion therefore excludes all point-transitive examples at these parameters.

The result combines ordinary structural mathematics, reproducible exhaustive computation, and kernel-checked terminal certificates. A Lean check of the terminal witnesses does not formalize the full structural reduction, the STS(13) classification or the C++ exhaustion. Intransitive examples and other parameter sets remain unresolved here. No gap was found in the reviewed conditional argument.
