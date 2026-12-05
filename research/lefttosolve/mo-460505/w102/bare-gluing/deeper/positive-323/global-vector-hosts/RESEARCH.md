# Universal vector-host support for rooted specimen 323

This study assumes a regular action of the additive group of the seven-dimensional ternary vector space, geometric lines of size three, and geometric planes of size 27. Every nonshort direction belongs to a unique vector subspace that is a geometric plane. The proof and the 27-point template classification are in `../../../../constructions/EXTENSION-112.md` from this directory. The full registered theorem remains open.

## Completed support census

The reduced-echelon enumeration visits 925,771 three-dimensional vector subspaces. A subspace meeting any of the 36 native long-direction supports can only occur in the separately enumerated native family. Its 71,975 surviving signed placements contribute 110,456 possible direction-total cells. Of 130,954 subspaces disjoint from every native support, 113,774 admit a template under the signed input and the nonvector-fragment prescriptions. They supply 88,631,941 signed models and 1,011,516 distinct possible cells.

A second enumeration intersects each subspace with its last-coordinate hyperplane and chooses the least representative of the complementary coset. It tests each of the 3,744 intrinsic templates directly. Both implementations produce the same complete 597,872-byte nonnative support mask, SHA-256 `7faf4511ad7a3609102e6dab1f9a32a33e2ed4bbfc2142aa89c7152a9e54534f`. The native upper envelope was verified by independent original-catalogue implementations.

Of the 795,704 nondegenerate signed long-line orbits, 578,772 are compatible with the fixed bare assignments. The 472,735 previously verified signed exclusions reduce this to 421,352. The combined host envelopes support 373,431. The remaining **47,921 signed orbits are impossible**, adding 143,763 previously unrecorded direction-total cells. The global union from this census is 616,498 cells with SHA-256 `fc9dac724d0d4a9c2e13187153f4c0e91995527f19a8b19e8e9b5b68da783808`. The signed sums 27, 28 and 981 on direction 1334 are excluded even without assuming that the marked nonvector plane contains point 39. These give independent obstructions inside the ten-value conditional investigation. Directions 41 and 1297 retain 677 and 879 possible sums at this stage.

The two solvers use the same fixed bare signed assignments, 3,481 independently verified nonvector fragments, and complete intrinsic 27-point template list. A missing long-line orbit is a whole-specimen obstruction because its three axes must lie in a compulsory vector host. A possible cell records a local template. Additional global conditions still apply.

### Reproduction

Run from the root of the W102 checkout. The ordinary exporters fix and verify both the original native and global signed input hashes.

```bash
p=research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/global-vector-hosts
w=$(mktemp -d)
node "$p/export-inputs.mjs" "$w"
g++ -O3 -std=c++17 "$p/host-sweep.cpp" -o "$w/sweep"
g++ -O3 -std=c++17 "$p/quotient-check.cpp" -o "$w/quotient"
"$w/sweep" "$w" 0 925771 "$w/echelon"
"$w/quotient" "$w" 0 925771 "$w/independent"
cmp "$w/echelon.bin" "$w/independent.bin"
python "$p/summarize.py" "$w" "$w/native-possible.bin" echelon
```

## Incidence-sensitive continuation

Run [47531331782](https://github.com/tharunekam/math-work/actions/runs/47531331782) owns the remaining 825,771 spaces from 100,000 through 925,770. Its first lane covers the half-open interval [100000,500000). Its second covers [500000,925771). The local intervals [0,25000) and [25000,100000) are complete and committed. These 100,000 physical spaces yielded 8,515,173 incidence-compatible signed models on 11,870 candidate subspaces. Each completed interval contributes a portable possible-cell mask under `coset-ranges/`.

The new condition equates local signed table cells whenever intersecting a compulsory nonvector plane with the candidate vector-plane coset identifies the same membership variable. All 26,594 certified global membership equalities are applied, with labels SHA-256 `af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc`. The scientific pin is `71e5e8fc3ef851005245e98bb6fc7f1076bf3ffe`, and the request is `e00109a72c2f8dacb4edeee8aec692ea8f758ec3`.

The two ranges use separate concurrency keys. Rerunning a failed lane validates previous receipts and skips them. A current inspection is available with `python "$p/finish-incidence-census.py" "$p/coset-ranges" "$w" --inspect`. Once the interval coverage is complete, omit `--inspect` to generate `$w/incidence-hosts-forbidden-sums.json` with only newly unsupported signed cells relative to this census. Later independent negative masks can overlap these deductions and should be combined by bitwise union.
