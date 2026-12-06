# Twelve further targets from collision-graph packing

For m in {727,728,806,807,887,888,970,971,1059,1060,1152,1153} and every c>m, there is an exact c-coloring of the countably infinite complete graph in which no infinite induced complete subgraph uses exactly m colors.

## Hereditary exclusions

Use the paired affine layers, collision bound and global label packing proved in [MATCHING38-656.md](MATCHING38-656.md). For each even order n below, the first bound comes from the layer and collision dynamic program. Enumerate every profile attaining it. In all cases the cell collision graphs fail to pack edge-disjointly into the complete graph on t labels. All cells sharing an endpoint give distinct collision pairs across layers, so failure rules out the profile in every underlying field and in disjoint unions. The reduction by one applies also to F9. The independent field intersection lemma needed at order 38 is unnecessary here.

| Selected anchors | Relaxed maximum | Profiles tested | Proved maximum bound | Targets |
| --- | --- | --- | --- | --- |
| 40 | 27 | 1 | 26 | 727, 728 |
| 42 | 28 | 10 | 27 | 806, 807 |
| 44 | 30 | 15 | 29 | 887, 888 |
| 46 | 33 | 2 | 32 | 970, 971 |
| 48 | 35 | 1 | 34 | 1059, 1060 |
| 50 | 37 | 4 | 36 | 1152, 1153 |

Write T(s)=s(s−1)/2. For each target take h in {1,2} so that m−h has parity T(n). The arithmetic checks give T(n−2)<m−h<T(n)−2Emax. At n−1 the parity is opposite. At n itself the lower bound excludes m−h, and larger selections contain an n-subset. At smaller orders T(n−2) is an upper bound. For h=1 give all tail edges one fresh color. For h=2 use a separate fresh color for anchor-to-tail edges. In the latter case a subset using no anchor has just one color. Hence the desired target cannot occur.

## Exact total and finite cases

The [higher capacity construction](higher-capacity.mjs) and [its cofinite proof](MATCHING36-50.md) give every sufficiently large internal total and explicitly identify the finite exceptions. The [different-residue construction](../../modulo-three/README.md) covers the exceptions with c and m unequal modulo three. For the other exceptions we use the two-class and three-class colorings, with every finite edge filled literally and every representative prefix palette checked. Every infinite subset has infinitely many tail vertices. Its finite selection reduces to a class cardinality vector by symmetry of the colors up to renaming.

Across the twelve targets the capacity calculation leaves 37,174 exceptional pairs. The different-residue result gives 24,790 of them. We verified the other 12,384 pairs individually, including 12,094 two-class witnesses and 290 three-class witnesses. They contain 218,591,205 finite edges, 2,037,618 attachments, and 45,372,507 representative palettes. Certificates, exact totals, group digests and counts are available alongside the executable. Run the following command in this directory.

```sh
node verify-ranges.mjs collision40-50-certificates.json collision40-50-report.json
```

The exact exported functions passed in V8. The research sources credit @ordinarybob for the paired and homogeneous constructions and @Air-crypto for the canonical transfer. The foundational large-parameter theorems and congruence methods are due to Stacey and Weidl and to Ranđelović. The companion [target 731](731-research.md) uses all four affine roles and a different tail coloring.

Stacey and Weidl developed the locally sparse four-set method. Ranđelović's Lemma 8 and proof of Theorem 3 describe the random four-set construction, the paired opposite-edge colors and the parity exclusion. The finite certificates here use the specified incidence systems and the homogeneous constructions credited in this repository. [Stacey and Weidl, 1999](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Section 3](https://arxiv.org/html/2512.04233v1#S3).
