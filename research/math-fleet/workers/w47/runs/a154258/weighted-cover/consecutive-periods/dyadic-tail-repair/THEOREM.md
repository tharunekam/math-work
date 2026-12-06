# Uniform repair of the localized binary deletion budget

Every subset A of the admissible even-index phase grid inherits the following lower bound. If at least a/4096 of the original full grid lies in A and survives the first eight dyadic fields, then the full dyadic survivor measure in A is at least

    a/4096 − (1112/4096 − β_k) + E_k/2^60,

where β has numerator 148570814888488195 (even input) or 148801162574507267 (odd), denominator 2^60, and E has numerator 181858004956782 or 1063666330433134, respectively. Negative lower bounds can be replaced by zero. The bounds hold uniformly for all assignments of residues to all dyadic-background characteristics. In particular every a≥584 (even) or a≥580 (odd) forces positive mass.

## From 21 fields back to eight fields

The eighth-field prefix floor is 1112/4096. The earlier 21-field computation reached J/262144 with J=67552 or 67600, but it combined 13 further fields jointly on the full grid. The independent marginal costs of those 13 fields are 8912/262144 and 8656/262144 in the two parities. Using marginals is valid even when A depends on the low fields and the chosen forbidden residues. Relative to a putative eight-field tail of 1112/4096−β, the additional price of using independent marginals is 5296/262144 even and 5088/262144 odd. Every deduction past the 21-field prefix in the older dyadic bound was an absolute marginal charge. We now reduce two such charges by more than the entire localization defect.

* **T=4096.** The previously unresolved part of the primitive integer after the two earlier certified extra factors consists of a single prime. Its primality is certified at W47 89e86698bf5ac05177dac38be801e0cceeb47fc9 with a checked elliptic-curve primality certificate. It had been charged for 18 prime characteristics at 670220511199830 units of 2^-60 each. Every even index phase consists of the 2048 even indices modulo 4096, since step 6 has gcd 2 with 4096. Binning the actual reduced shift modulo that prime by its low 20 bits gives maximal multiplicity 56 on these 2048² points, so its replacement charge on the four-phase grid is 224/4096². The integer histogram and independent replay are in ../conditional-prefix.
* **T=6144.** Removing all powers of the three earlier certified extra factors from the pinned unresolved primitive integer gives the 146-digit residual in primitive-tile-moduli.json. All its prime factors are at least 3073000001 and its size is strictly below that integer to the sixteenth power, allowing at most 15 distinct primes. Their prior charge was 878237318474622 units of 2^-60 each. We bound the histogram of every prime divisor of the residual without requiring its factorization.

## T=6144 discriminant certificate

Write R for the residual. In each phase let X consist of the 1024 values F_(2h+6i) modulo R and let Y consist of the 1024 squared values F_(2g+6j)^2 modulo R. They are multisets. Direct enumeration of the period gives the same sorted multisets for h=1,2, and likewise for g=1,2. The three necessary canonical profiles are (0,1), (1,0) and (1,1). There are two copies of the first two profiles in the even-input grid and four of the last in the odd-input grid.

Sort both multisets. Partition X by position modulo 8 and Y by position modulo 12, producing 96 disjoint product tiles covering the full 1024² points, including multiplicities. On a tile, group the sums X+Y by their actual residues modulo R and list the distinct residues r. Form the monic polynomial P(Z)=∏(Z−r) over Z/RZ. For every r compute gcd(P′(r),R) by a FLINT product tree, formal derivative and fast multipoint evaluation. All are 1 in every tile of all three profiles. Indeed if two distinct listed residues collided modulo any prime divisor p of R, then p would divide P′(r), contradicting the certificate. Consequently the previously counted multiplicity of the most frequent actual residue mod R in a tile is also an upper bound modulo every p dividing R. Summing those multiplicities gives 116, 96 and 108 in the three respective profiles. Thus every p has full-grid hit mass ≤424/2048² and ≤432/2048². The 288 raw records include each sorted input's SHA-256, distinct-root count, derivative gcd and true within-R peak. Their point counts total 1048576 per profile. The initial output used an exact-input cache for repeated root lists, which can be omitted when reproducing the computation.

## Consequences

Replacing the two old charges saves 23473912327763566/2^60 even and 23440926978930286/2^60 odd. Their excess over the entire old localization defects is E/2^60 above. Every formerly used restricted bound with E omitted now follows as a weaker inequality. This discharges the arbitrary-subset premise in TWO-EXCEPTION-LOCALIZED-FIBERS.md and AT-LEAST-THREE-EXCEPTIONAL.md, including their uniform-margin and pointwise consequences as previously stated. The stronger unconditional result on each input signature also has the separate 966-case finite proof in ../conditional-prefix. All conclusions concern modular covers and their established arithmetic transfers. Primality of a residual for every original input is still open.

## Replay

Compile conditional-discriminant.c from the parent directory (blob 78ef5032a3de100ba0fb5df2adba39b7656c8d95) with FLINT 3 and GMP. From this directory with primitive-tile.py, primitive-tile-moduli.json and the T4096 histogram receipt made available:

```sh
cc -O3 ../conditional-discriminant.c -lflint -lgmp -o discriminant
python primitive-tile.py 6144 0 1 0 96 ./discriminant > tile-6144-0-1.ndjson
python primitive-tile.py 6144 1 0 0 96 ./discriminant > tile-6144-1-0.ndjson
python primitive-tile.py 6144 1 1 0 96 ./discriminant > tile-6144-1-1.ndjson
cp ../conditional-prefix/T4096-histogram.json .
python dyadic-tail-repair.py .. ../../third-largest/joint-census/residue-covers/dyadic-12288-primitive-parts.json
```

The three native NDJSON outputs have SHA-256 digests 90ae487e824e3ddc98945526671c72070e8afe893fc6b6a3cc4cd922fb698379, 8ebf69d8c236a900d9061880b00f6e559be4c4bda9a7fa999a47bf4c9247320d and db87847419a2c26aea28af81467dca939bf3e91a5df6655ba9cb5fc775a86e9d. The full arithmetic result is results.json.
