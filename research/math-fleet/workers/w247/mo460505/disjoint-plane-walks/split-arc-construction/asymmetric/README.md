# A partial orbit in the 39 exterior pencils

Fix a split maximal 27-point arc in a Steiner 2-(66,6,1) design, with a marked Steiner triple subsystem S of order 13. Suppose the triples on the arc admit an order-thirteen permutation g preserving S. Even if g has no action whatsoever on exterior points, its translates of a single parallel class cannot occur nine times among the 39 exterior pencils.

The two regular thirteen-point orbits of g, its single fixed point, and the perfect-matching colors of the fourteen points outside S yield the 53 arc models in the [starter inventory](../c13-starter-inventory.json). The [normalization and the three cyclic mixed tables](../README.md) concern the same labeled triples. Each exterior pencil is a parallel class of nine triples on the arc, two in S and seven meeting its complement. Distinct chosen classes meet in at most one arc triple, and each of the 117 arc triples lies in exactly three chosen classes. The remaining 39 minus the fixed entries in the following search have completely free choices.

## Finite exhaustion

The [input generator](inputs.py) exhausts the two disjoint triples of S and then every rainbow perfect matching on the 14 remaining points with the seven permissible colors. It groups the resulting classes into orbits of length thirteen. No class is fixed, since its two triples in S cannot form an invariant two-set. If at least seven translates are prescribed, the full orbit must consist of mutually compatible classes. Indeed a subset of size greater than half of a group intersects each of its translates. Thus if two positions at difference d had more than one triple in common, a prescribed pair would also have this difference. We found 1,993 mutually compatible class orbits in the 53 models.

For each such orbit, choose the retained positions up to cyclic translation. The 55 four-element complement types give 109,615 initial subsets of size nine. All other exterior classes are variables. At every node the [solver](search.cpp) removes a class when its intersection with a chosen class contains at least two triples or when it meets a triple whose demand of three has been met. For an underfilled triple it compares the number of available classes through it with its demand. An undersupply prunes the node. Otherwise it branches on including the first such class, or on omitting it if the supply exceeds demand. Reaching 39 classes forces all triple demands to be met since their total is 351. These branches exhaust all extensions.

The 109,615 nine-translate cases used 24,635,461 recursive visits without a cutoff. The 495 anchored occurrences represent precisely the three labeled mixed tables in [the earlier enumeration](../README.md). Their exterior disjointness graphs admit maximum edge-disjoint six-clique packings of 13, 17 and 0, respectively. A direction design requires 26. The result allows arbitrary exterior six-blocks as well as arbitrary choices of the other 30 classes. The same three literal tables calibrate the search positively.

| Retained translates | Initial subsets | Recursive visits | Anchored solutions |
|---:|---:|---:|---:|
| 13 | 1,993 | 15,329 | 9 |
| 11 | 11,958 | 288,816 | 54 |
| 10 | 43,846 | 2,818,680 | 198 |
| 9 | 109,615 | 24,635,461 | 495 |

The [receipt checker](receipt.py) requires exactly one result per model, orbit and rotation class of the retained subset, zero cutoffs, no omitted models and exact equality with all three archived tables. It checks every leaf on its 117 demand constraints and all pairwise intersections. It binds the complete input and output streams by SHA-256.

```sh
python3 inputs.py > /tmp/arc-orbits.txt
c++ -std=c++20 -O3 search.cpp -o /tmp/arc-search
for k in 13 11 10 9; do
  /tmp/arc-search "$((13-k))" 300000 < /tmp/arc-orbits.txt > "/tmp/arc-$k.log"
  python3 receipt.py /tmp/arc-orbits.txt "/tmp/arc-$k.log" "$k" > "/tmp/receipt-$k.json"
  cmp "receipt-$k.json" "/tmp/receipt-$k.json"
done
```
