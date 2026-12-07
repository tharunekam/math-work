# Marked link sizes in the highest ordinary catalogues at orders sixteen to eighteen

| Ordinary family | Types | Maximum link independence per type |
|---|---:|---|
| 16 vertices, 335 edges | 958 | 958 have maximum six |
| 17 vertices, 405 edges | 2,028 | 2,028 have maximum six |
| 18 vertices, 485 edges | 823 | 487 have maximum six and 336 maximum seven |
| 18 vertices, 486 edges | 16 | Every vertex in every type has maximum six |

A second enumeration marks the centre and a destination set and counts edges induced in the centre's link. At orders sixteen and seventeen, deleting the unique induced edge for a seven-set gives 1,890 and 21,164 choices respectively. Explicit source words, marked sets and deleted triples accompany the counts. Since 335 and 405 are the ordinary extrema, this gives F(16,7)=334 and F(17,7)=404. At order eighteen it gives F(18,7)=485.

For every E485 ordinary model on eighteen vertices and every eight-set of destinations, its centre link contains at least two induced edges. Therefore deleting one ordinary triple cannot create an independent eight-set. Every augmentable E484 family has maximum link independence at most seven.

Run `python verify.py ordinary335.txt roster405.txt ordinary485.txt ordinary486.txt` to reproduce the receipt. The script accepts plain lexicographic incidence words, gzip copies, or the historical little-endian packed mask catalogues when their decoded words equal the pinned roster. Enumeration checks are native.
