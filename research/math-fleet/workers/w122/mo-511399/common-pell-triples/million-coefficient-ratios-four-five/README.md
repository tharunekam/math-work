# Million-coefficient searches at input ratios 1:4 and 1:5

For each \(h=4,5\), the search enumerated every integer triple \(0<a<b<c\le10^6\) for which both inputs \(x=1,h\) make
\[
(1+ax)(1+bx)(1+cx)
\]
a square. Primitive normalization produces 3219 models for \(h=4\) and 3419 for \(h=5\). The two primitive lists are disjoint.

| Raw source inputs | Primitive models | Exactly two recovered | Three | Four | Five | Exact direct square tests |
|---|---:|---:|---:|---:|---:|---:|
| \(1,4\) | 3219 | 2883 | 326 | 9 | 1 | 90936 |
| \(1,5\) | 3419 | 3343 | 71 | 3 | 2 | 90039 |

The input counts use the full primitive-model interval \(1\le x\le10^6\) and group words with coefficients of absolute value at most two on the zero input and the smallest three available positive inputs. The group search includes all four rational two-torsion translations. The complete source-triple enumeration and the subsequent input ranges are distinct parts of the statement.

Three models reach five inputs in this search.

| Primitive triple | Every recovered input |
|---|---|
| \(1,5,26\) | \(1,4,24,97,17480760\) |
| \(1,24,97\) | \(1,3,5,26,3480\) |
| \(1,11,316075\) | \(3,15,29,28733,237629\) |

All three are previously known five-input models. The last is Petričević's published example. Each recovered input is verified by exact multiplication, including those outside the direct input interval. [Complete Petričević example](../../cremona-origins/CompleteFive316075.md) · [Complete prior five-input classes](../eleven-five-mark-classes/README.md)

## Source coverage

Write \(\operatorname{sf}(u)\) for the positive squarefree kernel. Three positive integers have square product precisely when their squarefree kernels can be written
\[
gu,\quad gv,\quad uv
\]
with \(g,u,v\) pairwise coprime and squarefree. Each prime in the product occurs in zero or two kernels, giving the three factors by pairwise intersections. Reordering gives \(g\le u\le v\).

Group each coefficient \(a\) by \(\operatorname{sf}(1+a)\) and record its second kernel \(\operatorname{sf}(1+ha)\). The enumeration exhausts the first-kernel triples above. For each coefficient pair \(b,c\) in the last two groups, the required second kernel of \(a\) is
\[
\frac{\operatorname{sf}(1+hb)\operatorname{sf}(1+hc)}
{\gcd(\operatorname{sf}(1+hb),\operatorname{sf}(1+hc))^2}.
\]
An exact lookup in the first group gives every coefficient triple. The two inexpensive binary masks can only reject absent kernels. Every survivor passes the full kernel comparison.

Both ratios inspected 77279233 squarefree-kernel triples and 333781063 coefficient-pair combinations. Their binary-mask survivor counts were respectively 121472955 and 122196950.

If the original coefficients have common divisor \(g\), the primitive coefficients have known inputs \(g,gh\). The verifier preserves those inputs before deduplication and computes every further square product exactly. [Earlier complete ratios 1:2 and 1:3](../million-coefficient-two-inputs/README.md)

## Mordell–Weil rank across the complete source boxes

Every one of the 6638 primitive source curves has rational Mordell–Weil rank at most eight. Exactly two attain rank eight.

| Two-Selmer rank upper bound | Primitive source curves |
|---:|---:|
| 1 | 3 |
| 2 | 202 |
| 3 | 1714 |
| 4 | 2702 |
| 5 | 1587 |
| 6 | 384 |
| 7 | 44 |
| 8 | 2 |

The two curves at the last line are \((2596,20351,374999)\) and \((155681,803735,878042)\). Each has eight explicitly exhibited points independent modulo squares and torsion, matching its two-Selmer upper bound. The rank-eight certificates independently check every local image using a binary coefficient matrix. [Two exact rank-eight models](../two-rank-eight-models/README.md)

For each primitive model set \(p=c(b-a), q=b(c-a)\), then divide both roots by the largest common square \(s^2\). The split equation is \(Y^2=Z(Z-p/s^2)(Z-q/s^2)\). The rank verifier factors all root differences and computes the full local Kummer images at two and every odd bad prime. It adds the real sign constraint. Global class masks use arbitrary-width integers, covering all support sizes in the census.

Each stored lower bound uses the two rational root points and the known inputs, accounting for their actual span modulo squares. In the presence of divisible rational two-torsion, the lower bound still subtracts two from the full Kummer dimension. The upper bounds in the first seven rows of the table can exceed the actual ranks.

## Replay

~~~sh
node verify-census.mjs
node verify-ranks.mjs
~~~

The source census uses the exact verifier from the earlier million-coefficient packet. The data were generated again after a runtime replacement. Both raw-search and mark-recovery counts matched their earlier receipts. A further complete verifier replay compared every raw coefficient row and every recovered model and mark against the shipped data. The rank verifier independently reran the full two-Selmer sweep for all 6638 curves.

Both standalone verifier bodies passed in cloud V8. The native runtime was offline during this packet, so the Node file-loading entry points await native replay.
