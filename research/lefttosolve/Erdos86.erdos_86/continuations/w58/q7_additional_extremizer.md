# A 304-edge seven-cube outside the released 180 classes

The mask below defines a square-free \(Q_7\) graph with 304 edges and exactly 96 squares containing two edges. In the 180 isomorphism-class representatives released with Minamoto's catalogue, the numbers of two-edge squares are 0, 6, 12, 18, 24, 114 or 120. Any cube isometry permutes the coordinate squares and preserves their occupancy counts. Thus this graph belongs to an additional isomorphism class. The comparison is against the catalogue identified by the source commit and blob in *q7_orbit_masks.json*. The value of the unrestricted seven-cube maximum is due to Zhou et al. [Catalogue](https://github.com/minamominamoto/c4free-hypercube/blob/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b/q7_orbit_witnesses.json). [Upper bound](https://arxiv.org/abs/2611.27284).

```
dbff96696996bdffdbff69969669bdffdbff96696996bdff3ce7e7dbe7dbdb6662bdbd7ebd7e7ee1917e7ebd7ebdbd6278e7e7e7e7e7e798
```

The least-significant bit denotes the first edge, in contrast to the serialization order used by the released JSON. For axis \(i\), compress the lower endpoint by removing bit \(i\) to obtain \(s\in[0,63]\). Its edge occupies bit \(64i+s\). The graph has 48 squares with one edge, 96 with two, and 528 with three. This accounts for all 672 squares. The sorted directional counts are 42, 43, 43, 44, 44, 44, 44. Thirty-two vertices have degree four and the other 96 have degree five.

Start with the first released representative and allow changes only on the boundary of the three-bit Boolean function with truth table 0x8e on axes 0, 1 and 2. This boundary contains 96 edges. Deleting 22 and inserting 22 within this set gives the displayed graph. A complete direct verifier reconstructs the two graphs as sets of vertex pairs, enumerates the affected mask, and checks every square in the witness and all 180 input representatives.

```bash
python3 -B q7_firsthop_witness.py q7_orbit_masks.json
```
