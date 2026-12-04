# Mixed trace construction and local content

- `real_trace.md` independently computes the entire real period, proves positive pair cancellation on two gaps, and derives the ordering, unique real gaps, and pivot bound for the mixed traces 2 and 3.
- `denominators.md` proves the unrestricted local content theorem for every integer relation whose coefficient sum is nonzero modulo three, including the bad prime 3. It records the separate trace-two denominator divisibility.
- `rectangles.cpp` and `complete.py` carry out an exhaustive search with a single bounded pivot of a primitive seed rectangle and no bound on either companion or the remaining column. The unchanged helpers in `../algebra_after7/{reverse_quartic.py,unequal_trace.py,reduced_mask.py,reduced_polynomial.txt}` and `../elliptic/group.py` are dependencies.

To reproduce in the repository scratch tree, from this directory:

```sh
g++ -O3 -std=c++17 rectangles.cpp -o /tmp/w14_rectangles
/tmp/w14_rectangles 16000 >/tmp/w14_rectangles.tsv 2>rectangles16000.txt
python complete.py /tmp/w14_rectangles.tsv >complete16000.txt
```

Let (b,c) be the old trace-three point and (h,r) its companion with r<c. Divide b,c,h,r by their rational gcd, so the four entries are positive primitive integers, and impose only c≤16000 on the resulting quadruple. The real bounds give r<c, h<b and b³<2c³, so all four entries are at most 20158. Distinctness makes both pairs (h,c) and (r,b) strictly unordered pairs of different entries. Enumerating every collision h³+c³=r³+b³, with both side assignments and all four orderings, covers every eligible primitive quadruple. There are exactly 203162403 strict pairs in the auxiliary range, 108137 pairwise collisions and 55208 eligible primitive oriented rectangles. The program completes each third trace-three point uniquely as 3P−R with exact rational arithmetic; 17861 completions have six distinct positive roots and s>c. Each fails a necessary modular test on the entire unknown trace-two quartic. The tests admit projective roots at infinity when the quartic leading coefficient vanishes, and skip a prime if a known normalized root has a denominator divisible by that prime.

This also excludes every mixed-trace grid whose primitive *shared column* has old pivot c≤16000. By the content theorem its trace-three column is then integral, and the common gcd of the resulting four-entry rectangle is an integer, so making the rectangle primitive can only decrease c. The comparisons impose no bound on s, the old trace-two root, or the two other trace-two roots. The computations only cover the specified construction.

The two short computation logs form part of this package. The 55208-row intermediate is reproducible and omitted.

`multiplier_sections.md`, `multiplier_boundary.gp` and `multiplier_boundary.txt` exclude mixed-trace rational-function constructions from every integer arithmetic progression of multiples on any one constant-gap Fermat parameter curve. The obstruction does not require a height cutoff or a primitivity assumption on the indices.

`elliptic_seed_review.md`, `audit_elliptic_seed.py` and `audit_elliptic_seed.txt` give an independent review of the three elliptic-seed strips. They verify both Cartier determinants and the cover trace by direct point counts at each of the 160 recorded certificates.

`translated_sections.md` extends the moving-multiplier obstruction to arbitrary rational translations satisfying the trace-two identity whenever the difference of the two multiplier maps is nonconstant. `translated_boundary.gp` and `translated_boundary.txt` certify the real and Galois specializations in the proof.
