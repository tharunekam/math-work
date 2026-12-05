# Compulsory native planes in the marked-62 search

The root assumptions are specimen 323, membership of point 39 in its first marked nonvector plane P, and D(1334)=62. There are exactly three choices for mandatory native support 1. For each such choice, every one of the other 35 rooted supports still requires a vector plane and a compatible signed table. The immutable native catalogue contains 60,217 signed rows across all 36 supports. Its survivor bitmaps are at `968fc79ba452813f50590cb86290a191fa4653d6`.

Let H be one of these vector planes. For every translate C=a+H, the two planes P and C are distinct. If their intersection has two points, it contains their unique line, and this line is the entire intersection. Thus a point of P can have at most two other marked points in the same H-coset. A native row prescribes the physical third point t−x−y whenever the direction of x−y lies in H. The screen propagates these joins together with the already fixed signed joins and per-point incidence implications. It rejects a row on a conflicting signed assignment, a forced exterior point, a 28th marked point, or a fourth point in a single native coset.

There must be at least one admissible row for every mandatory support. A point required by every viable row of that support is a member of P. If every viable row prescribes a signed value on one projective axis, the union of those values is exhaustive on that axis. Intersecting such unions from different supports and assigning singletons preserve all completions. The combined signed-and-membership search repeats these operations to a fixed point. A recursive node splits either a direction into its signed options or a mandatory support into its remaining rows. Every split lists the complete set of children. A candidate leaf or a pending leaf is preserved explicitly.

The finite point tests use the exact size 27. Conditional on an optional point, the algorithm follows all known signed joins between its required points and the existing marked points. Once the remaining point domain is small enough, it enumerates every way to reach size 27 and tests all pair joins. The 15,000-combination threshold bypasses the enumeration entirely on larger domains. For a signed long-line orbit, the numbers of physical pairs of each of its three projective directions must agree: each completed line contributes precisely one pair in each direction, and every such pair lies on a unique line. In a completed 27-point marked plane, any difference with more than three occurrences must be a period, giving all 27 occurrences. These give additional necessary filters for a candidate point set.

Use a checkout containing this document and the following commands from the repository root. On Node releases without `Uint8Array.fromBase64`, preload the repository's `node-base64-compat.mjs` using `--import`.

```sh
d=research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/conditional-39/native-host-check/marked-62
node "$d/validate-native-screen.mjs"
node "$d/census-native-marked-62.mjs" /tmp/marked-62-support6.json
cmp "$d/d108-native-support-6.json" /tmp/marked-62-support6.json
node "$d/signed-native-marked-62.mjs" classify 1379 /tmp/marked-62-coupled.json
cmp "$d/d108-coupled-native-1379.json" /tmp/marked-62-coupled.json
node "$d/search-native-marked-62.mjs" 1379 1572 3527 7 /tmp/marked-62-tree.json
```

The native reference test checks 975 outcomes for 325 choices of a signed table on a 27-point flat. They include admissible transversal configurations, admissible one-dimensional intersections, incorrect line signatures and impossible intersections containing four points. At the support census milestone, the three root alternatives each have exactly 55 of the 1,792 rows of support 6. Testing all 14 surviving signed totals and propagating the other 34 supports leaves only D(108) in {502,980,1572,1977,1978}, with 15 support-6 rows per root alternative before recursive enumeration. The complete census and initial coupled records are at `3e7a58b210551fbce86d8605087df7725f3bd0e9` and `2388a180f6d388b87b5f585082676a79035d1484`.
