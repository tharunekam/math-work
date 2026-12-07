# All possible vector hosts under D112=1637

These calculations concern the unsplit, original regular translation specimen 323 under the single signed condition \(D_{112}=1637\). The physical signed master is pinned at [a5027200](https://github.com/tharunekam/math-work/commit/a5027200a811cb745cb3b9abf5fe300d98f288b1). It has 897,250 forbidden signed cells. The 116 entries in [D112-signed.txt](D112-signed.txt) comprise the original 109 signed axes, the three arms of the conditional long family, and four previously proved short directions. All 109 vector host planes must satisfy these records, including those containing none of the already specified long axes.

## Enumeration and forced underlying plane

The C++ program enumerates all 925,771 vector three-spaces in \(\mathbb F_3^7\) by unique reduced row echelon form. Each contains 13 projective directions. The necessary local plane classification supplies exactly 468 partitions into four shorts and three disjoint collinear long triples. The two possible totals on a long triple are the two vector representatives of its missing fourth projective direction. All three constituent arms must admit the same signed total. The checker requires the prescribed labels and the signed blacklist on every arm. Each accepted partition allows its long-orbit signs to be chosen independently from those tests. This local condition relaxes constraints on the other projective planes.

Exactly 170,285 underlying vector spaces allow at least one local pattern. Among them, 169,172 contain no prescribed long axis, 1,112 contain three and one contains six. The complete point-incidence relaxation over the ternary field has rank 830. Its unique coloop is forced with coefficient one because open projective direction 35 occurs in only this vector plane. The 13 directions and the four original short labels are in [D112-compulsory-host.txt](D112-compulsory-host.txt). The remaining three unknown long axes in it, 832, 855 and 890, share the two possible totals 35 and 58.

Two distinct vector host planes meet in at most one short direction. Enforcing this restriction against the forced plane removes 5,419 previously eligible planes, leaving 164,866. The complete reduced incidence matrix has rank 826, accommodates the required all-one vector, and has the same unique compulsory column. The published rank receipts give a basis, domain hash, and explicit dual coefficient witness for the compulsory plane. These modular ranks decide this linear relaxation only.

## Signed projection

Ignoring the forced-plane intersection restriction first gives 1,706 previously untouched signed families with no carrier. Including it yields 3,379, of which 3,377 are long and two are short. The new counts correspond to 10,133 separate physical signed cells. The two short labels would add a fifth short to the forced plane, at direction 832 or 855. The full conditional master now excludes 907,383 signed cells; its decompressed LSB-first SHA-256 is `5ed5aad905d3002b10d0ec1eb2aa81e18c4dc2f73d02b40b40defa4b434aa375`.

A second program takes each excluded long family on an ordered vector basis \(d,s,v\). For a fixed long family there are 121 possible three-spaces, indexed by the projective points in the five-dimensional quotient by \(\langle d,s\rangle\). Only 27 unsigned patterns contain the fixed long block. The replay checks all 408,617 long-family/space pairs. Forced-plane intersections exclude 255,185. The short-label test excludes 17,806, and the two remaining long orbits cannot be placed in 135,626. Both short conclusions are checked directly against the forced plane. [Full master](D112-pruned-projection.json) · [Independent replay](D112-zero-replay.json) · [Final matrix rank](D112-pruned-rank.json)

## Reproduce

From this directory, prepare the decompressed mask from `../D112-conditional-complete-census.json` with Python 3. The only binary dependencies are a C++17 compiler and the Python standard library.

```sh
python -c "import base64,json,pathlib,zlib; p=json.load(open('../D112-conditional-complete-census.json')); pathlib.Path('prior.bin').write_bytes(zlib.decompress(base64.b64decode(p['bitmask_zlib_base64'])))"
c++ -std=c++17 -O3 enumerate-host-domain.cpp -o census
./census prior.bin D112-signed.txt all.u16 all-cells.u16 > full-counts.json
python check-host-domain-rank.py all.u16 > rank.json
python project-host-carriers.py all-cells.u16 prior.bin D112-signed.txt unforced.json
./census prior.bin D112-signed.txt pruned.u16 pruned-cells.u16 D112-compulsory-host.txt > pruned-counts.json
python check-host-domain-rank.py pruned.u16 > pruned-rank.json
python project-host-carriers.py pruned-cells.u16 prior.bin D112-signed.txt projected.json
python verify-zero-carriers.py prior.bin projected.json D112-signed.txt D112-compulsory-host.txt > independent.json
```
