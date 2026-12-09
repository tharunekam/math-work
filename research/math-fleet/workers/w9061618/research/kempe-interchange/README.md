# Two-color interchanges for 272,764 original geometries

Fix each of the twelve spokes through point 12 to its own label. Color an ordinary block from the labels of the spokes it avoids. A chosen uncolored block has the fewest available labels. When no label is available, try two colors `c,d`. Exchange them in every component of the induced two-color intersection graph that contains a neighbor colored `c`. Accept the exchange when every switched block avoids the spoke of its new label and the chosen block can use `c`.

The natural priority completes 272,645 models. The fixed priority `10,5,1,8,0,4,9,2,7,11,6,3` completes the remaining 119. The original geometries are the complete unpruned ranks six through nine. The replay checks 15,678,219 block labels, 148,591,918 intersecting block pairs and the multiplicity of all 21,275,592 underlying point pairs. Every model covers each of the 78 point pairs exactly once.

`all-ranks.json` and the four receipts record the measurements and the exact palette ledgers. These are numerical receipts. `E19KempeInterchange.lean` proves the palette-preserving graph operation. `E19KempePalette.lean` implements the constructor and checks its output against the existing twelve-color predicate. Its finite component search tracks the union of twelve sites. A separate replay compared that representation to explicit graph traversal on all 13,145 geometries requiring a first interchange and on the 119 second attempts. The native workflow compares the exact packed color word for every second-priority geometry and audits all declarations. The stock reduction and both prospective registered child files are tracked in the adjacent stock-matching-reduction directory.

To reproduce one rank, check out revision `72dcb59b57adc64d1d728485c065d18789731e6c` as `original` and run the following command from this directory.

```sh
node check-interchanges.mjs /path/to/original/research/lefttosolve/Erdos19.erdos_19/lower-palette-census/original 9 rank-9.json
cmp receipts/rank-9.json rank-9.json
```
