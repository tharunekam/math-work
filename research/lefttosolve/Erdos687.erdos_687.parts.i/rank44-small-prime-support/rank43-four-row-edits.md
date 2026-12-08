# Four row changes cannot extend a rank-43 maximum to width 618 while retaining its interior

Normalize a maximal width-610 rank-43 gap with coprime endpoints at offsets 0 and 610. Keep the parity row fixed. If a rank-44 cover produces an even width of at least 618 with an interior containing all the old interior offsets, then it changes at least five of the 42 odd prime residue classes of the original pattern. A row change may select any new prime or a different residue of its old prime. The one extra rank-44 prime is free. The statement applies to both maximal orientations of rank 43 and allows arbitrary sizes for every replacement prime.

The parity row covers the 305 odd interior offsets. On the even offsets write $h=d/2$. The 42 odd rows cover $h=1,\ldots,304$, and the old boundary indices are 0 and 305. Any width of at least 618 containing this block has 308 consecutive covered half-indices containing $[1,304]$. Their left endpoint lies in $\{-3,-2,-1,0,1\}$. It is sufficient to rule out retaining 38 specified odd rows and filling with five arbitrary rows. This also includes changes of fewer than four original rows, since extra released rows can always be restored as they stood. The second physical orientation is exactly the reflection $h\mapsto305-h$.

For every one of the $\binom{42}{4}=111{,}930$ choices of released rows, remove all half-indices already covered by the other 38. A multiple-hit repair row has an odd prime $p\le307$ outside the 38 retained labels, because two remaining positions differ by at most 307. Generate every residue class of every such prime with at least two hits. Try each allowed class or skip its prime. A row with at most one remaining hit may always be deferred and represented by an unused large singleton prime. At a search node with $h$ holes and $b$ labels left, let $m_p$ be the largest number of current holes in any surviving class modulo $p$. If the sum of the $b$ largest $\max(0,m_p-1)$ is below $h-b$, a cover is impossible. This bound relaxes intersections between row choices and so can only overestimate the attainable coverage. The search enforces no condition on the final boundary offsets: it excludes coverage of the interior alone.

| Half-index start | Released quartets | Search nodes | Covers |
|---:|---:|---:|---:|
| -3 | 111,930 | 810,425 | 0 |
| -2 | 111,930 | 222,733 | 0 |
| -1 | 111,930 | 154,152 | 0 |
| 0 | 111,930 | 222,059 | 0 |
| 1 | 111,930 | 222,513 | 0 |

All 559,650 cases completed twice. The first enumeration used independently sliced quartet indices; the separate readable full traversal in [the checker](rank43-four-row-edits.mjs) has no node cap and reproduced all five counts and all 1,631,882 visited nodes. [The certificate](rank43-four-row-edits.json) includes both start-residue vectors and the immutable earlier rank-43 classification. This is a local obstruction for unchanged classes around a fixed old maximal interval. It makes no assertion about the global rank-44 maximum or covers that move away from this interval.
