# Complete finite point-pool searches and four integral-input lists

The pinned tuple sources, exact square checks, halving identities and rational-origin tests are recorded in [RationalTuples.md](RationalTuples.md). This continuation records the completed searches on every one of the 86,373 sextuple-derived curves.

## The full radius-two computation

Every source curve was enlarged by the canonical point with monic abscissa one, its rational halves, and rational halves of the sums of the other supplied points with the input-zero point. The native GMP engine then enumerated every signed word of \(\ell^1\)-norm at most two, modulo simultaneous negation, and every rational 2-power torsion translate. All original supplied points were also included literally.

| Exact quantity | Count |
|---|---:|
| Curves | 86,373 |
| Successful half choices | 345,792 |
| Words modulo negation | 2,921,312 |
| Finite torsion-translated visits | 11,600,391 |
| Eligible coordinates | 675,142 |
| Necessary pair edges | 1,363 |
| Maximum clique number | 3 |
| Exact rational-origin quotient tests | 401 |
| Omitted origin pairs | 0 |

The three coefficient charts carrying at least three pool inputs are

\[
\begin{array}{c|l}
(a,b,c)&\text{positive inputs in this pool}\\
\hline
(1,6,595)&5,8,98\\
(7,32,19975)&9,69,89\\
(1,5,31621)&3,15,6323.
\end{array}
\]

The compressed 86,373-row table has raw SHA256
`6b47105343659749e549265962ee0911a7e98ba2c6e41c24c8cb2ff561b05e8d`.
The table includes every processed curve and every exact origin statistic.

## Group-preserving basis replacements

A second engine replaces a generator by its sum or difference with another generator, followed by a sign and rational 2-power torsion adjustment. Such replacements preserve the generated subgroup after adjoining that torsion. A generator which becomes torsion can be removed.

The selection score is the binary length of the maximum of the reduced numerator and denominator of the abscissa of its eighth multiple. A replacement strictly decreases the selected score. The implementation performs at most eighty such replacements before enumerating the new word ball. The score selects a finite computational basis and requires no canonical-height estimate.

Every supplied point is again included explicitly. Every generated half is verified by doubling on the original monic equation.

Three further complete finite searches were performed.

| Point-pool family | Curves | Radius | Words | Finite translates | Origin quotients | Omitted pairs |
|---|---:|---:|---:|---:|---:|---:|
| Almost-septuple sources after basis replacements | 600 | 6 | 919,040 | 3,675,537 | 19 | 0 |
| Sextuple sources whose radius-two graph had an edge | 1,105 | 6 | 769,054 | 3,080,035 | 1,520 | 0 |
| Five specified positive or overlapping source classes | 5 | 10 | 3,930 | 15,715 | 50 | 0 |

The 600 almost-septuple pools have no chart with three positive integral inputs. Their remaining necessary triangles were exhausted by the nineteen exact quotient tests.

The other two searches both recover exactly four charts with at least three inputs. They are \((3,8,2915)\), \((1,6,595)\), \((7,32,19975)\) and \((1,5,31621)\). The maximum multiplicity is four, on \((1,6,595)\). The exact inputs are given in the next section.

All these assertions quantify over the specified finite word pools and all their rational positive integral coefficient normalizations. The initial finite generator counts are included in every row.

## Four complete fixed-model classifications

The existing `genericCover` implementation was applied directly to all four positive models. It enumerates every locally admissible square class and closes the corresponding generalized Pell orbits using its effective bounds. The entire native Node entrypoint was then run independently, reproducing every class receipt and every square root exactly.

| Primitive coefficients | Every positive integer input | Admissible square classes |
|---|---|---:|
| \((1,6,595)\) | \(5,8,48,98\) | 4 |
| \((7,32,19975)\) | \(9,69,89\) | 4 |
| \((1,5,31621)\) | \(3,15,6323\) | 8 |
| \((3,8,2915)\) | \(1,2,121\) | 4 |

These four lists quantify over every positive integer input on the displayed coefficient model. The explicit ordinates and each computational case appear in `complete-fixed-fibers.json`. The all-origin finite-pool search recovers the fourth input \(48\) on the first model after the group-preserving replacements.

The arithmetic engine and its proof are inherited from the existing repository's generalized norm-cover work. The new wrapper imports that production entrypoint directly. [Pinned arithmetic implementation](https://github.com/tharunekam/math-work/blob/90d0d81239692c0cd3801b34c57102f8b56a6678/research/math-fleet/workers/w122/mo-511399/sadowski-special-fibers/verify_generic_norm_cover.mjs)

## Reproduction and independent checks

The previously published `replay.py` was run end to end again. Its source audit reproduced all 86,373 classes and all three earlier-corpus overlaps. Its 600 radius-four rows matched byte for byte, and its five-input control passed.

Run `python3 replay-pools.py` for this continuation. It reconstructs the full source pools, repeats the radius-two table, performs the three group-preserving follow-ups and compares all recorded row bytes. The source curves and arithmetic programs remain those pinned in the preceding packet.

Run `node verify-fixed-fibers.mjs` to repeat the four complete fixed-model classifications through the production entrypoint.

The complete standalone continuation has now passed. It reproduced every row of the 86,373-curve baseline and all three deeper point-pool searches, then replayed all four complete fixed-model lists.
