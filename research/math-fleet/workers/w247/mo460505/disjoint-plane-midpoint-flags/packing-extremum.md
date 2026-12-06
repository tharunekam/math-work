# Excluding 95 coplanar cross-line pairs

Let $P,R$ be disjoint planes. Make a bipartite graph on their 26 lines on each side, joining coplanar lines. Write $E$ for its number of edges. At each vertex, its neighbors are pairwise disjoint. The existing [line-packing bound](several-centers.md) gives $E\le95$, with $E\le94$ if either plane is noncyclic. We prove $E\le94$ in the cyclic–cyclic case as well.

In a cyclic STS(13), the 13 *scarce* lines each belong to exactly one packing of four pairwise disjoint lines. The 13 other lines are called *dense*. Every four-line packing contains one scarce and three dense lines. These statements are direct enumerations of the 26 displayed blocks in [the model checker](verify.cjs). A line neighborhood has at most three lines of either class. If its counts are $s,d$, then $3s+2d\le9$. Equality occurs only at ((3,0)) or ((1,3)). A neighborhood with one scarce and three dense lines is uniquely determined by its scarce line.

Suppose there were 95 edges. Write the class totals $a,b,c,d$ in row-major order, scarce before dense on both sides. Each is at most 39. Weighting the neighbors of the 13 lines in each row class and each column class gives

```
3a + 2b ≤ 117     3a + 2c ≤ 117
3c + 2d ≤ 117     3b + 2d ≤ 117
a + b + c + d = 95.
```

Enumeration of these four small integers gives precisely two possibilities.

* **30, 13, 13, 39.** Every dense row and every dense column has three dense neighbors and one scarce neighbor. The 13 scarce columns have total neighborhood weight 116. Twelve have weight nine. The other has weight eight and hence two scarce neighbors and one dense neighbor. Four of the scarce columns have three dense neighbors, one has one, and the other eight have none. Partition the dense rows by their unique scarce neighbor. The five groups have sizes $3,3,3,3,1$. The dense neighborhoods of all rows in a group coincide because their common scarce neighbor determines the whole four-line packing. The one row in the singleton group has three dense neighbors. Every such column would have to contain groups totaling three rows, including the singleton. The other groups all have size three. This is impossible.
* **29, 15, 15, 36.** All four weighted class sums equal 117, so every vertex has neighborhood counts ((3,0)) or ((1,3)). Among the dense rows exactly twelve have type ((1,3)), and the other has type ((3,0)). The dense columns have the same type counts. Five scarce columns have three dense neighbors, and the others have none. The exceptional dense row meets three of these five scarce columns. Deleting that row leaves twelve dense rows grouped by their scarce neighbor, with sizes $3,3,2,2,2$. Again each group has identical dense neighborhoods. The three rows per active dense column must therefore be a union of entire groups. A group of size two cannot meet any active column, whereas each of its rows has three dense neighbors. This rules out the second table.

For a fixed ordered pair let $s_z$ count reflections from $P$ into $R$ about $z$. Each edge contributes at most three equal-center pairs, so the total of the binomial coefficients `choose(s_z,2)` is at most $3E\le282$. Reuse the bounds on two centers and the [seven-partner constraint](saturated-centers.md). The recurrence in [the executable](packing-extremum.cjs) uses total mass 169, budget 282 and the enumerated triangle capacity by subset size. If the largest center has nine matches, it allows at most seven further centers of size eight. For largest size $2,3,\ldots,13$ its flag upper bounds are respectively

```
0, 56, 168, 280, 370, 448, 520, 513, 488, 450, 414, 396.
```

Thus every ordered plane pair supports at most 520 flags. The global lower bound of 2,629,500 ordered flags forces at least **2,529 unordered disjoint plane pairs** to occur. The former bounds 521 and 2,524 remain reproducible from the original recurrence with budget 285.

Run `node verify.cjs > receipt.json`, then `node packing-extremum.cjs`. Its output is recorded in [packing-extremum.json](packing-extremum.json).
