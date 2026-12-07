# A universal gap for the original Vega degree polytopes

Let $i\geq3$, take any of the four original Vega hosts obtained by the two allowed apex and core deletions, and let $w$ be a nonnegative weighting of total one. Assume every host neighborhood has $w$-mass at least one third. There exists $0\leq y\leq w$ of mass one half with unordered edge cost at most

$$\frac{135554929}{6794772480}
=\frac1{50}-\frac{1702603}{33973862400}
<\frac{399}{20000}.$$

The largest upper bound in this proof comes from the core deletion at index 16. At index three the maximum from the direct four-host certificate is $25061/1260000$. Its independent geometric verification is at 5e7d008e065c283f24fc184ca86ce801d83a7237.

| Apex and core deletion | Index cases and tail intervals | Group polarizations | Final maximum |
|---|---:|---:|---:|
| 0,0 | 25 | 76,026 | 106431697/5335154688 |
| 0,1 | 27 | 60,531 | 135554929/6794772480 |
| 1,0 | 25 | 52,881 | 230433821/11551113216 |
| 1,1 | 25 | 41,058 | 6777721/339738624 |

The 102 index cases include the endpoints at infinity of all four final intervals. The signed inverse, comparison of ordinary donor offsets, and projective formulas come from 20ef17edf0ba777540de66e6d88a52519a72df53 and 2598e7666bff2870fc31b69d0a98206408649a77. The verifier from be2737844b74f3ce074b48d1e936cad23cbc58cf recomputes all 230,496 group polarizations from the new source orders.

## Physical half allocations at the finite exceptional indices

For the core deletion with its apex present and $4\leq i\leq15$, the packet also prescribes joint allocations at every extreme point of the physical degree polytope. Write $w_a=R_a/Z_a$ for its extreme points, indexed by $a$. Each menu item $j$ gives an independently specified half allocation $s_{ja}$ at every corner. Each allocation either selects a certified integer vector of total $Z_a$ below $2R_a$ and then divides by $2Z_a$, or uses one of the proportional group orders. Its mixture coefficient $p_j$ is a positive integer divided by one million. The verifier checks every coordinate bound and the exact mass of every allocation.

For an arbitrary $w=\sum_a\lambda_a w_a$ in that finite polytope, set $s_j=\sum_a\lambda_a s_{ja}$. Every $s_j$ is feasible and has mass one half. Its unordered edge energy is $s_j^T A s_j/2$, with $A$ the literal original graph adjacency. The program bounds all the numbers $\sum_jp_j s_{ja}^T A s_{jb}/2$. Multiplying by $\lambda_a\lambda_b$ and summing proves that the average energy of the feasible $s_j$ is at most the recorded bound. At least one $s_j$ attains this inequality. The construction permits distinct vertex choices at different corners for a given menu item.

The twelve additional verifications cover 23 through 56 extreme capacities and 10,242 original polarizations. They use arbitrary-size integers, including the denominators of the proportional group fills. A second implementation independently computes the degree-polytope corners and checks every polarization of the twelve cases. The implementations agree on every maximum. The integrity test checks six concrete mutations to the certificate.

## Slightly smaller neighborhood mass

Write $k=9i-6-\mu-\nu$. The normalized regular host weighting $q$ has every row sum $k/(3k-1)$. If the neighborhood masses of $w$ are at least $1/3-\varepsilon$, choose $a=\varepsilon/(\varepsilon+1/[3(3k-1)])$. The weighting $(1-a)w+a q$ now satisfies every one-third inequality. A half for this weighting loses at most $a$ total mass when clipped to $w$. Refill this missing mass $d\leq a$ anywhere in the unused capacities of $w$. Its contribution against the remaining half is at most $d(1/2-d)$, and the new mass has internal edge cost at most $d^2/2$. The total increase is at most $a/2$. Therefore the strict conclusion below $1/50$ holds whenever

$$\varepsilon\leq\frac1{29997(3k-1)}.$$

This consequence requires every original host row to satisfy the stated inequality, including rows with zero weight.

## Replay

Run `python verify_hybrid_degree.py` in this directory. Its output is `hybrid-degree-v2.json`. It reads `segmented-priorities-v2.json` and the decoded `point-corners.json.xz.b64`. The parent directory supplies the signed inverse and original projective implementation. Run `python test_refined_corners.py` for the six negative tests. Run `node replay_refined_corners.cjs point-corners.json` with the decompressed corner packet to reproduce the independent verification. The earlier group-only calculation is preserved in `segmented-arithmetic-v1.json`.
