# Reflection-cover search checkpoint

**Scope:** research for w18 / `Erdos552.erdos_552.parts.ii`. The root remains
unsolved. This checkpoint contains paper arguments and reproducible finite
computations, not new Lean-verified theorems. Verified Lean sources are frozen.
No search is running.

## Exact class and normalization

For a symmetric off-diagonal array f over Z/q, join (i,x) to
(j,f_ij-x). This gives q^2 vertices, degree q-1, and one perfect matching
between each pair of fibers. It is C4-free exactly when, for each i != j,
the q-2 differences f_ik-f_jk (k != i,j) are distinct. Equivalently, the
three opposite-edge sums on every four distinct indices are distinct.
A cycle cannot repeat a fiber at opposite vertices, since a matching
would then give two vertices of one fiber the same neighbor.

The search normalization is exhaustive:

1. Fiber translations f_ij -> f_ij+c_i+c_j make f_0j=0.
2. Adding one common h to every internal entry (i,j>0) preserves all
   inequalities: opposite-edge sums acquire h or 2h uniformly. This works
   for even q as well. It makes one row-1 entry zero.
3. The q-2 entries in row 1 are distinct. Permute indices 2,...,q-1 to
   sort them. Therefore enumerate all q-2-element subsets containing zero,
   equivalently all two omitted nonzero residues: binomial(q-1,2) patterns.
4. Search every value of every remaining entry. No further restriction is
   imposed.

## Completed independent searches

| q | Result over cyclic Z/q | Four-set CSP nodes | Direct row-difference nodes | Patterns exhausted |
|---|---|---:|---:|---:|
| 4,5,6,7 | Witnesses | Receipts | Receipts | — |
| 8 | Exhaustive negative | 12,045 | 52,171 | 21 / 21 |
| 9 | Witness | 239 | 382 | — |
| 10 | Exhaustive negative | 1,908,942 | 9,722,196 | 36 / 36 |

The q10 runs took 3.47291s and 4.91304s, both below explicit limits of
50 seconds and 50 million nodes; both exited zero. The second solver made
97,221,960 value attempts. The original Python q8 exhaustive search also
had 52,171 nodes. The earlier interrupted Python q10 run was UNKNOWN and
is superseded by these two completed runs.

**The negative result is confined to cyclic reflection arrays.** It does
not exclude general permutation covers, other groups of order q, or an
eventual all-large-q construction. In particular F_8's additive group is
not Z/8. These computations have not been certified in Lean.

## Saved witness and independent validation

One q6 witness is

```
* 0 0 0 0 0
0 * 0 1 2 3
0 0 * 2 1 5
0 1 2 * 5 4
0 2 1 5 * 0
0 3 5 4 0 *
```

It gives 36 vertices, degree 5, 90 edges, maximum codegree 1, and 20
triangles. Complete q4,5,6,7 and q9 arrays are saved in
`cover_reflections_results.json` and `cover_reflections_more.json`.
The q9 graph has 81 vertices, degree 8, 324 edges, maximum codegree 1,
and 84 triangles. The independent validator constructs all adjacency sets
and checks every distinct vertex pair. Its current receipt checks 15
witness outputs from all three search implementations and hashes every
input file.

## Diagonal-completion obstruction

Let r_i=sum_{k!=i} f_ik and S=sum_{g in G}g. The omitted difference pair
{u,v} has sum S-r_i+r_j. A full reflection diagonal d_i would require
`(d_i+r_i)-(d_j+r_j)=S`. Three rows force S=0. Hence even cyclic groups
never allow such a completion. When S=0, every possibility has
d_i=K-r_i; the validator tests all q constants. Every saved small witness
has no reflection diagonal completion.

For prime q, an arbitrary permutation diagonal is also forced to be a
reflection: the union of the two omitted translations is one bipartite
2q-cycle, with only two perfect matchings. The q5 and q7 examples thus
also obstruct arbitrary diagonal completions preserving all off-diagonal
matchings.

There is an infinite such obstruction: for q=2^a-1>=7, use fibers
i in F_(2^a)^* and f_ij=log(i+j). The missing differences are
{0,log(i/j)}. Primitive-ratio pairs force every candidate permutation
diagonal to be a reflection; row sums r_i=-log i then force
d_i=K+log i. Setting alpha=exp K requires
alpha in {1+j/i,1+i/j} for every ratio j/i!=1. A fixed alpha permits
at most two ratios, fewer than 2^a-2. These covers therefore never admit
a fixed-fiber permutation-diagonal completion. This does not forbid an
unrelated plane embedding or provide bounded-gap cover orders.

Full proofs, higher moments, and character-matrix necessary conditions
are in `COVER_REFLECTION_AUDIT.md`.

## Reproduction and provenance

Run from this directory:

```
g++ -std=c++20 -O3 -Wall -Wextra cover_reflections_csp.cpp -o cover_reflections_csp
g++ -std=c++20 -O3 -Wall -Wextra cover_reflections_direct.cpp -o cover_reflections_direct
./cover_reflections_csp 10 50 50000000
./cover_reflections_direct 10 50 50000000
python cover_reflections_validate.py cover_reflections_results.json cover_reflections_more.json cover_reflections_csp_controls.json cover_reflections_direct_results.json
```

| Source | SHA256 |
|---|---|
| `cover_reflections.py` | `3d978faac9ba073a25f690dd019f2067ce6987bc95d7737049132bff49ef8dc3` |
| `cover_reflections_csp.cpp` | `7293f0d2aa1b6b58a1b5b63ab5ccb780fd26f9acbb69486f30bba65ee9a41841` |
| `cover_reflections_direct.cpp` | `4de37814bf115b1dcd3416992767641203ca724cf8956667976f0a8981740871` |
| `cover_reflections_validate.py` | `c0bf5075b8e1ec3dc7ee7837f8a43fe6ed662201ef5d062e1b01401933b1c415` |

Receipts: `cover_reflections_csp_controls.json`,
`cover_reflections_q10_csp.json`, `cover_reflections_direct_results.json`,
and `cover_reflections_validation_current.json`. Compiled binaries and
caches are reproducible and should not be committed.
