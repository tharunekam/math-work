# Four row changes cannot extend a rank-43 maximum to width 618 while retaining its interior

Normalize a maximal width-610 rank-43 gap with coprime endpoints at offsets 0 and 610. If a rank-44 cover produces an even width of at least 618 with an interior containing all the old interior offsets, then it changes at least five of the 42 odd prime residue classes of the original pattern. A row change may select any new prime or a different residue of its old prime. The one extra rank-44 prime is free. The statement applies to both maximal orientations of rank 43 and allows arbitrary sizes for every replacement prime.

## Keeping the parity row fixed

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

## Reversing the parity row requires at least eleven changes

If the new parity row covers the even offsets, put $d=2h+1$ for the sites it misses. The old interior contains $h=0,\ldots,304$. A consecutive window of 308 half-indices containing this required block has left endpoint $u=-3,-2,-1,0$. Every old odd row with original start residue $a_p$ tests $2h+1+a_p\equiv0\pmod p$. Inspecting all 42 original odd rows leaves 77 sites for each $u=-3,-2,-1$ and 78 for $u=0$. Removing any of the old rows can only enlarge this stock.

Even granting the repair labels full freedom to use original primes, each of these four fixed stocks requires exactly 12 distinct odd-prime classes. The negative search at budget 11 permits every odd prime through 307 and all singleton replacements thereafter. It takes 257,257,257,238 nodes for the four offsets, respectively. The following single list of pairs $(p,h\bmod p)$ covers all four stocks directly:

`[[3,0],[5,0],[7,2],[11,2],[13,0],[17,4],[19,3],[37,7],[41,28],[43,24],[47,29],[53,20]]`

If $d$ original odd rows are changed and one extra prime is added, at most $d+1$ prime classes are available to cover this stock. Thus a reversed parity incurs at least 11 original odd-row changes. The list of twelve covers the isolated stock. Additional holes created by actually releasing old rows remain a constraint for an extension of the original pattern.

## The sharp width for four edits is 612

With the original parity, width 614 would already cover 306 consecutive half-indices containing $[1,304]$. Their first site can be $-1,0$ or $1$. Trying all 111,930 choices of four released classes for each starting site, with five freely chosen replacements, gives no cover. The three searches use 810,351, 845,848 and 890,425 nodes. With reversed parity, the old interior by itself includes the 305 test sites $h=0,\ldots,304$ at physical position $2h+1$. The old odd rows leave 77 holes there, requiring the same twelve-class minimum confirmed above. Thus even preserving the original interval after reversing parity requires at least eleven odd-row changes.

It follows that the maximum width among all rank-44 gaps whose interiors contain the old extremal interior, with at most four old odd rows replaced, is exactly 612. The [one-extra-prime witness](rank43-maximal-gap-extensions.json) already attains this width with no old odd-row changes.
