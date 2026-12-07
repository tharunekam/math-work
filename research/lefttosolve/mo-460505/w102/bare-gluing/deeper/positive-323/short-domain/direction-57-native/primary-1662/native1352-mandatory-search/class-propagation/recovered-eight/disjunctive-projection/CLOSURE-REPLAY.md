# Replaying the conditional incidence update

The calculation fixes specimen 323's original native plane 7#1352. All 31 plane identifications follow from signed facts already present before the new 800 exclusions. The same noncollinear triple lies in a labeled fragment and a specified translate of another fragment. Their containing planes therefore coincide in those translated coordinates. The file `translated-identity-scan.json` specifies the triples, translations and obstructed signed totals.

The starting data have 18,421 positive and 510,642 exterior incidences. With the 119 fixed signed directions, an interior point and any signed line through it give the equivalence of the other two point memberships. Closing these equivalences, the 31 translations, and the prior 7,612,947 incidence-class labels adds 6,577 exterior incidences. Two interior points together with a newly proved exterior point yield 921 previously unrecorded conditional long negatives and one additional nonshort fact. The new conditional total is 1,559,151 physical cells, SHA256 `1ca5001cc92261398d3591c46c1550dbe7ce8f6be8d1a2035640ee2ea85f73a0`.

The directory `../classes` must contain the byte-exact outputs of W102's `native1352-mandatory-search/prepare-class-1352.py`. In particular `classes.u32` has SHA256 `00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981` and `physical.u8` has SHA256 `c3933c886b5a531fe7137cf8297b48a8df62116bb9cd65d4decfd1118bb4c45d`. The signed predecessor and compressed bare data inputs are described in `COVER-PROJECTION.md`.

```sh
python recheck-translated-planes.py
g++ -std=c++17 -O2 close-fixed-incidences.cpp -o close-fixed
./close-fixed ../classes/physical.u8 ../classes/classes.u32 known.tsv identities.tsv physical-1352-saturated.u8
python project-new-exteriors.py
OPENBLAS_NUM_THREADS=1 python audit-physical-closure.py
```

The C++ checker merges equivalence classes. The separate NumPy/SciPy replay reconstructs all 31 positive noncollinear intersections and all signed-line edges, takes sparse graph connected components and independently verifies each of 922 physical witnesses. After the update, all 4,753 distinct alignments of an unresolved positive triple were tested for an interior/exterior mismatch that would force a new line. None gave such a mismatch.

For the separate signed-clause discovery pass the original 4,962 weighted clause rows are in `native-logic15-compressed.json`. After inflating its `raw_zlib_base64` payload to `native-logic15.json`, `combine-logic.py` reconstructs `logic-qualified.json` from the geometry master. The positive verifiers accept the published proof records directly. Rename or copy `signed-1554321.json` to `all-four.json` for `combine-logic.py`.

The same search did not expand any of the fifteen outstanding native19 descendants. Their completeness remains a separate prerequisite to an exclusion of donor 7#1352.
