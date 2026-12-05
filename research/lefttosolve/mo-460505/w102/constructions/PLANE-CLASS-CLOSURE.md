# Gluing partial 27-point planes on the Bose embeddings

Assume a translation-invariant balanced Steiner geometry on the 2,187 elements of
`F₃⁷`. A noncollinear triple generates a unique 27-point plane. Two planes
sharing four distinct points coincide, since a line has only three points.
Consequently two mandatory fragments sharing a known noncollinear triple, or
four arbitrary points, belong to the same plane.

In the four-host assignment in `strong-hosts.json`, direct joins on any rooted
triangle pass the 27-point cutoff. Four gluings suffice to disprove its
extendibility. The four seed triples used are (0,29,162), (967,970,1691),
(1,29,189), and (208,452,714). Their successive unions have 15, 22, 27, and
28 points. The previous union and the next fragment share, respectively, the
known noncollinear triples (162,590,18), (29,189,179), and (189,208,967).
Each fragment is reconstructed from the prescribed joins on its seed, so every
one of those 28 points is compulsory. The standalone certificate is
`strong-hosts-4-obstruction.json`. Run
`python verify-class-conflict.py` from this directory; only the Python standard
library is required. `strong-hosts-4-receipt.json` gives the complete point set.

For the broader finite search, `check-plane-classes.cpp` identifies translated
noncollinear triple labels by anchoring their minimal ordered pair of
differences. A disjoint-set structure remembers the translation offsets of
equal planes. A cycle with a nonzero offset supplies a period, so the
corresponding component closes under the period. Components retain explicit
points and reject the addition of a 28th one. The single-pass calculation on
the 221 previously surviving labelled Bose specimens rejected 15. The closure
of merged components also propagates prescribed joins and all new common
noncollinear triples. An optional four-point check handles four-point sets
on which all six differences have unknown joins. Every other set of four
points already contains a known noncollinear triple. A candidate passing these
finite checks is only a partial assignment.

When a mandatory point set has affine dimension at least four, any ambient
collinear triple in it is a native geometric line. Otherwise its direction
would be nonshort, and its unique three-dimensional vector host would put the
three geometrically noncollinear points in a common host coset. The whole
geometric plane would then lie in that rank-three coset. The final filter
iteratively adds native joins obtained this way and checks the short-direction
cap and the already known long defects.

The command to rebuild the compiled screen on a C++17 system is
`g++ -O3 -std=c++17 -shared -fPIC check-plane-classes.cpp -o /tmp/check-plane-classes.so`.
The inputs to `python screen-plane-classes.py --force-shorts` are
`rigid-bose-screen.json` (8,800 labelled trials on all 22 abstract Bose
survivors and all 50 Sidon types) and `forced-host-scan.json`. The 8 labelled
embeddings of each factorization/type pair are samples. These quantities do
not count all possible presentations or solve the original existence problem.
