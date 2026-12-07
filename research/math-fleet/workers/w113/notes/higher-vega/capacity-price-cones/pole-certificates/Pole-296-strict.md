# Every weighting of the closed Vega16 pole cone 296 is strictly sparse

Let β(w) be the minimum unordered physical edge weight induced by a half of the normalized capacity vector w. Every capacity vector in original forest representative 296 satisfies

    β(w) ≤ 1/50 − 1/6,207,936,000,000.

The estimate includes weights having zero coordinates. The stated margin uses the smallest positive diagonal separately in every cell. The worst cell follows original facets 28, 23, 16 and 39. The replay checked 189,138 primary diagonals and 212 additional polarized inequalities.

## Where equality in the first certificate could occur

Take any one of the 379 original cells. Write w as a convex combination of its normalized generators wᵢ/Wᵢ with coefficients λᵢ. The primary certificate supplies doubled physical halves zᵢᵏ and multiplicities cₖ of total C. The normalized slack of the mean energy has nonnegative coefficients

    dᵢⱼ = [4 C WᵢWⱼ − 25 Σₖ cₖ (zᵢᵏ)ᵀ A zⱼᵏ] / (200 C WᵢWⱼ).

Here A is the original symmetric adjacency matrix. Thus β(w) ≤ 1/50 − Σᵢⱼ dᵢⱼλᵢλⱼ. For 317 cells all diagonal coefficients are positive. In the remaining 62 cells, retain exactly the generators with dᵢᵢ=0. There are at most seven in any one cell and 49 distinct generators in their union. Equality in the primary bound forces every generator used by the convex combination to have zero diagonal.

## A physical half on each possible equality face

On the convex hull of each retained set the companion certificate gives a uniformly better physical half. Sixty sets need a single original selector. Each remaining set uses two selectors of multiplicity one. The smallest normalized coefficient before division by 200 is 1/4, giving secondary margin h≥1/800. The verifier recomputes every diagonal from the source and tests every cross coefficient in every secondary set. The original 74,409,787 nonnegative coefficients are established by the complete-cone checker.

Let t be the sum of the coefficients λᵢ at positive-diagonal generators. If there are m such generators and their smallest positive diagonal slack is d, Cauchy–Schwarz gives a primary margin at least d t²/m. The smallest positive numerator of a diagonal slack is at least 1, and the full packet has C≤10,002, Wᵢ≤225 and m≤2,438.

When the cell contains retained generators, take their optimal secondary half and any half on the other generators. The convex combination of these two halves is feasible. Every pair of half-vectors has ordered cross cost at most 1/4, and a single half has unordered cost at most 1/8. Its energy is therefore at most

    (1−t)²(1/50−h) + t(1−t)/4 + t²/8 ≤ 1/50−h+t/4.

For t≤2h this leaves margin at least h/2. For t≥2h the primary bound leaves at least 4dh²/m. A cell with no zero diagonal already has t=1 throughout. The crude common denominator bounds alone give margin 1/39,503,499,120,000,000,000. Replacing these common bounds by the actual d and m of each cell gives the stated larger margin, including all limits on the boundary.

The primary certificate and its separate original-source replay are recorded in Pole-296-pyramids.md. Run `node verify-pole-296-strict.mjs` to reconstruct the secondary hulls, verify the additional physical halves and recompute the stronger per-cell uniform constant.

