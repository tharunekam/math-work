# Induced weak-six-free subsets in published colourings

Balko and Valtr made their 2015–2017 ordered-triple colourings available on [Martin Balko's project page](https://kam.mff.cuni.cz/~balko/ES_SAT/). The cited 33-vertex table avoids strong seven-gons. Baek and Balko subsequently proved the corresponding existence result for weak seven-gons in Theorem 7 of [The Erdős–Szekeres Conjecture Revisited](https://doi.org/10.4230/LIPIcs.SoCG.2025.13). We analyze the specific Balko–Valtr tables named in the machine-readable results. Their original colourings and the associated seven-gon results are attributed to their authors.

Every weak six-gon uses at most six distinct labels. On four labels the only potentially long pair with the same ends would require opposite signs on the same triple. Consequently its minimal supporting subsets have five or six labels. Build a literal mask for all colourings on each of those two sizes and evaluate each induced subset in the source table. Remove six-label obstructions containing a forbidden five-label subset. Every obstruction in the large table contains one of the retained sets.

Split the ordered labels into a left and a right half. Propagate all wholly internal forbidden sets to supersets in the respective half. For each remaining left set L, every cross obstruction whose left part lies in L forbids its right part. For each right part precompute the bitmap of eligible right sets containing it. Removing the union gives exactly the compatible right sets. Count these by combined cardinality through the requested threshold and reproduce one literal sign table and chain check at each attained size.

| Source size | Subsets of size 14 | Size 15 | Size 16 | Size 17 or more |
|---|---:|---:|---:|---:|
| 27 | 47,951 | 3,439 | 0 | 0 |
| 31 | 403,449 | 40,852 | 1,583 | 0 |
| 33 | 3,470,750 | 439,360 | 21,369 | 0 |

These exact maxima apply to subsets of the named input tables. Run `node verify.mjs` to fetch the authors' vectors and reproduce the counts.
