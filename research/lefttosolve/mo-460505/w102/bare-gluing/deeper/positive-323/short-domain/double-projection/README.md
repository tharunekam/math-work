# Two further conditional exclusions in specimen 323

Assume D(1297)=1834 in the bare specimen. The compulsory signed orbit with sum 850 has a vector host. The earlier complete enumeration identified 233 possible ordered pairs for the two vector hosts, with 77 possible values of D(850). Among the nine choices which already uniquely fixed both hosts in the original 529-table census and survived earlier pencil-capacity tests, 776 and 1745 imply inconsistent plane membership. The current upper bounds are 231 ordered pairs and 75 values.

The proof for 776 uses ten physical off-line joins and a single incidence equality in a translate of fragment 461. The proof for 1745 uses 56 physical joins and 12 incidence equalities. The independent checker reads actual signed defects, complete 27-point vector hosts, the pre-existing plane membership classes and 7,612,947 prior physical flags. Both chains start at a compulsory membership and end at a certified exterior class. The seven remaining cases produced no immediate incidence contradiction or plane of more than 27 compulsory points. Their projected flags and counts are recorded in nine-results.json.

A pencil component consists of off-line points necessarily belonging to the same plane through one fixed three-point line. Any translated fragment containing two points of that line contains all of it. Its membership is constant across each component. Two such owners sharing a component through one established off-line point have equal planes and equal complete membership vectors. These rules justify the two incidence-equality types that occur in positive-conflicts.json.

## Original-coordinate reproduction

Use the checkout containing this directory. From the parent short-domain directory set a writable scratch directory and run the following commands. Python 3, NumPy, Node, and a C++17 compiler are required. The case replay itself uses Python's standard library.

```sh
work=$(mktemp -d)
NODE_OPTIONS='--max-old-space-size=230 --max-semi-space-size=2' python replay-signed850-hosts.py --work "$work/cold"
OPENBLAS_NUM_THREADS=1 python double-projection/prepare-double-projection.py "$work/cold" . "$work/projected"
python double-projection/verify-double-host-conflicts.py "$work/projected" "$work/cold/geometry45.bin" double-projection/positive-conflicts.json
g++ -O2 -std=c++17 double-projection/project-double-incidences.cpp -o "$work/projector"
python double-projection/check-double-projection.py "$work/projector" "$work/cold/geometry45.bin" "$work/projected" "$work/replayed.json"
cmp "$work/replayed.json" double-projection/nine-results.json
```

The original 529-table, 233-survivor finite census is pinned at c3133dbcb81a70b88173f8651e99980c6df4fbca, the post-Horn incidence proof at 0e84001a776b8c9a4e6d70be9422adb558da0699, and the prior 143,056-cell conditional union at b85c2d6072dacb0c51782d7e6e0ad288213f432e. The new two signed families add (104,776), (850,776), (924,776), (396,1745), (850,1745), and (1138,1745). All six were absent from the previous conditional union. Every result in this directory assumes D(1297)=1834.
