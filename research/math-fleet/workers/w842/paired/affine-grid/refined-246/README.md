# Refined affine grids: target 246

For every integer c > 246, an exact c-coloring of the countably infinite complete graph can avoid every infinite induced clique with exactly 246 colors. This follows from the earlier affine-grid construction, a sharper bound on twenty-four selected anchors, and the complete deterministic finite replay included here. Native Lean verification is pending.

This extends the recorded packet, without a claim of research priority. The paired-edge and homogeneous templates follow @ordinarybob's public constructions. The affine directions are classical. The existing affine-grid sources and proof are pinned at [dd79f9c504db04fd27d90bbf7ed03ea381ac895e](https://github.com/tharunekam/math-work/tree/dd79f9c504db04fd27d90bbf7ed03ea381ac895e/research/math-fleet/workers/w842/paired/affine-grid). The [public problem brief](https://lefttosolve.com/p/opg-exact-colorings-of-graphs/agent.txt) and [prior eventual avoidance results](https://arxiv.org/html/2512.04233v1) give the surrounding attribution.

## A stronger hereditary bound

Use the earlier model: each label has two A anchors; each layer assigns labels injectively to B,C endpoint pairs. A retained cell identifies two pairs of disjoint edges, with fresh colors private to each pair. A selected set of s anchors consequently has T(s) - 2e colors, where T(s) = s(s-1)/2 and e counts its fully present cells.

Any four distinct A labels form a complete rectangle in at most two layers. This property holds for odd-prime affine coordinates when each unordered direction pair is used at most twice. The diagonal partition of a four-point parallelogram is unique in odd characteristic, and determines the direction pair. Restricting layers, deleting cells, and taking disjoint components preserve the property.

Fix t fully selected A labels. If h other selected anchors are available to layers, the ordinary layer allocation bound is the recurrence
D_t(h) = max(D_t(h-1), max over 2 <= w <= h of D_t(h-w) + min(t, floor(w^2/4))),
with D_t(0)=0.

For t=4, classify a layer as exceptional only if it contains exactly two selected B endpoints, two selected C endpoints, and all four cells. At most two layers are exceptional. Every other layer with w selected endpoints contributes at most floor(4w/5): this is immediate for w >= 5, while w <= 4 follows by checking the two endpoint-side sizes and excluding the complete rectangle at w=4. Thus the sharper bound is

F_4(h) = max over 0 <= r <= min(2, floor(h/4)) of 4r + floor(4(h-4r)/5).

The twenty-four-anchor bounds, indexed by t=0,...,12, are

0, 11, 13, 13, 14, 14, 13, 12, 9, 9, 4, 1, 0.

Every twenty-four-anchor subset therefore has at least 276 - 2*14 = 248 colors. A larger subset contains such a subset, and adding vertices cannot remove existing colors. On at most twenty-two anchors there are at most 231 colors. On twenty-three anchors the palette has odd cardinality, since T(23)=253 and every cell removes two. Both internal values 244 and 246 are excluded for every subset.

The fourteen-cell bound is sharp within the family. Take the four A labels (0,0),(1,0),(0,1),(1,1) over F_5. Two layers with coordinates (x,y), using endpoint coordinates {0,1} on each side, contribute four cells each. Two layers with coordinates (x-y,y), using the same endpoint coordinates, contribute three cells each. This uses eight A anchors and sixteen layer endpoints and has 248 colors.

## All sufficiently large exact totals

The unchanged p=5 construction realizes every internal total k > 8001. A component on n=50+10q+r anchors, 0 <= r < 10, has cell capacity 25q+floor(r^2/4). At n=128 twice its capacity is at least 3n-6. At every 129 <= n <= 257 twice its capacity is at least 3n; at most twenty-one layers are needed, within the thirty permitted copies.

For n >= 129, write n=129t+r, 0 <= r < 129. Use t-1 components of size 129 and one of size 129+r, preserving total twice-capacity at least 3n. For k>8001 choose the least n with T(n)>=k and matching triangular parity. Then n>=128. The even deficit is less than 3n-6: the prior matching triangular parity is n-3 when n is even and n-1 when n is odd. Retain exactly (T(n)-k)/2 cells.

Give the infinite tail one new color internally and all edges from anchors to the tail a second new color. An infinite subset containing an anchor uses two plus its internal palette, while an infinite subset of the tail uses one. Since internal244 is excluded, the target 246 is avoided. The full color count is k+2.

## The complete finite range

For k <= 8001 the verifier reuses the exact finite capacities of the earlier affine-grid family: full affine labels over primes 3,5,7 with permitted layers and partial layers, and ordinary rectangular labels with at most two full layers and a third layer of at most three endpoints. Deleting cells realizes every even deficit below a supplied capacity.

For c>246, exactly 1,079 totals are left by these explicit finite constructions. The largest is 7507. The deterministic generator finds 1,059 two-class homogeneous witnesses and 20 witnesses with a singleton third class. No finite table is required to reconstruct them.

The generator searches bounded class sizes up to 256. For a fixed template, attainable palette sizes are nondecreasing in each class size. It propagates the first forbidden second-class occupancy as the first-class size grows. The singleton search solves its linear or quadratic palette equations exactly in integers. All selected witnesses are then checked by a separate literal edge-color construction and a three-dimensional prefix count. The checker does not trust the search equation.

The independent replay verifies 1,079 graphs, 4,134,168 literal finite edges, and 1,115,606 representative class-prefix palettes. The largest graph has 250 anchors. Permuting vertices within a class preserves palette cardinalities, so these checks cover every infinite subset's finite anchor intersection.

## Reproduction and status

Run node verify246.mjs. Only standard Node modules are used. The program regenerates every finite witness and repeats the actual color replay, all 224,652 four-label tests over F_3,F_5,F_7, the refined layer bound, and the component capacity checks.

The generated sorted rows have SHA-256
805fc75629fd58be1a1b1067621b2db5a677ff696edb65150c3887c2d46f3e30.

The full program's arithmetic and literal-check core was executed from the exact supplied source in the available JavaScript runtime. A native Node launch and a Lean translation remain separate pending checks; no hosted job or upstream filing is implied by this research record.

The same refined recurrence yields 1,001 hereditary excluded internal counts up to 9591 and suggests a larger follow-up. That broader finite completion is not asserted by this target 246 packet.
