# Fixed-order bounds from deletion spectra

A colour represents a realized distance. If it has $h$ unordered pairs on $n$ vertices, its total multiplicity over all one-vertex deletions is $(n-2)h$. Each pair survives exactly $n-2$ times. The least and greatest deletion counts therefore bracket $(n-2)h/n$.

The geometric inputs are the lower-order spectra from Amit and Claude's classification at commit f60293a1805d5574a842e128c09d9d1d884dc78c. The calculation tracks frequencies and survives relabelling of points and colours.

## Thirteen points

A one-rare example has at most six colours, since each common colour requires at least 14 of the 78 pairs. Every twelve-point deletion has at least five colours by the finite classification.

With five colours, every deletion has spectrum $(3,12,12,15,24)$ and retains all five colours. The rare colour cannot retain 12 or more pairs, since that would cost at least $12+24+15+14+14=79$ global pairs. Consequently every deletion retains exactly three rare pairs. This requires $11h=39$, impossible for integral $h$.

With six colours, the rare size satisfies $1\le h\le8$. Suppose a deletion retains $d$ pairs of this colour. Then $d\le h$, and each of the other five entries $x$ forces at least $\max(14,x)$ global pairs. Of the eleven sorted twelve-point spectra only two pass $h+\sum\max(14,x)\le78$.

| Deletion spectrum | Global rare size $h$ | Deleted rare size $d$ |
| --- | --- | --- |
| $3,6,12,12,15,18$ | 3 | 3 |
| $6,12,12,12,12,12$ | 6, 7, 8 | 6 |

The global size fixes the deleted size. This gives $11h=39$ or $11h=78$, both impossible.

## Fourteen points

The unique-diameter exclusion rules out the seven-colour equality boundary. In the remaining case every thirteen-point deletion has exactly six colours and one of these spectra.

| Type | Deletion spectrum |
| --- | --- |
| A | $13,13,13,13,13,13$ |
| B | $6,12,12,12,12,24$ |
| C | $3,6,12,15,18,24$ |

A one-rare example has five common colours, each of size at least 15, among 91 pairs. An A deletion forces $h\ge13$. A B or C deletion would then cost at least $13+24+4(15)=97$ pairs, so all deletions are A. This requires $12h=14(13)$.

If a C deletion occurs, $h+24+18+3(15)\le91$ and hence $h\le4$. A B deletion retains at least six edges of each colour. Therefore all deletions are C and have exactly three rare pairs. This requires $12h=42$.

In the remaining case all deletions are B. The size-24 class gives $h\le7$, so each deletion retains six rare edges. It follows that $12h=84$ and $h=7$. The pair budget now forces $(7,15,15,15,15,24)$. Every deletion preserves all 24 pairs of the unique largest colour, whereas their deletion sum must be $12(24)$.

## Verification scope

DeletionAverages.lean encodes the mean obstruction using eleven twelve-site spectra and three thirteen-site spectra. DeletionMeanTransfer.lean expresses the mean witnesses for the original pairMultiplicity. The two-mean computation also excludes all fifteen- and sixteen-point one-rare cases with at most seven colours, using the lower-order source catalogues. The upper eight-colour boundary at sixteen uses the unique-diameter exclusion.

The graph recurrence recovers the lower-order lists from the 4,667 seven-site six-colour patterns. Geometric completeness at the base and the exhaustive recurrence remain further Lean obligations. Independent exact-coordinate replay is recorded in independent-replay.json.
