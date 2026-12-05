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

## The bare four-host ancestor is impossible

The selected original underlying Bose plane in `filtered-bose-base.json`
already forbids every extension, even with no host choices prescribed.
Its seeds (0,83,1421) and (0,480,887) each force six points of affine
span 81, including an ambient triple in directions 852 and 1379 respectively.
Both directions must be native. After adding their prescribed native joins,
(0,9,643) forces 28 points. Run `python verify-bare-forced-shorts.py` to
reproduce the two affine ranks and all 25 final joins. The recorded
`bare-forced-shorts-obstruction.json` contains the entire certificate.

## Five-host assignment for specimen 185

Across the 8,800 sampled labelled embeddings the successive survivor counts
were 325 after mandatory direct triangle hulls, 221 after vector host support
checks, 206 after the single direct class pass, 145 after the fixed-point
class calculation and 38 after forced native joins and the cap check. Testing
all 121 possible three-dimensional vector spaces through every specified
two-dimensional long support against the resulting class constraints left the
same 38. They lie in three Sidon types: 23 of type 6.18, eight of type 6.20
and seven of type 6.19. The full 38 are stored in `host-existence-scan.json`
as rows with status zero and an index into `rigid-bose-screen.json`.

The frozen five-host trial is `guarded-185-five.json`
on `host-search-base-185.json`. Specimen 185 uses factorization 388, root 9,
and Sidon type 6.18. Its fixed assignment has five locally complete vector
hosts. Exhaustive checks concern the assigned local planes, the prescribed
partial joins and the listed necessary conditions. They do not enumerate all
possible global completions. The five choices were found in a randomized
search with seed 534140 and a cap of 12 signed host attempts per remaining
orbit per round. A second run from the frozen five choices with seed 534141
and limit 160 tried 4,960 signed candidates without adding a sixth. The
search did not exhaust all possible sixth hosts or all first five choices.

Run `python verify-sample-185.py` to rebuild the checker in a fresh temporary
directory, reconstruct the signed joins, check the original K10 factorization,
verify every local triple, and rerun the ambient filters on the frozen five
choices. It prints the JSON receipt in `guarded-185-five-receipt.json`.
The long support host availability scan records the number of separate
ordinary subspaces that pass the stated necessary checks. It does not certify
jointly compatible host orientations or a completion of the finite design.


## Exhaustive exclusion of the frozen five hosts

The five placements in `guarded-185-five.json` cannot occur together in a
completed geometry. Of the 31 outstanding Bose long-line orbits, zero-based
orbit 24 has the fewest unsigned local placements, 270. Each of the four
sign choices on its two remaining supports was tested. All 1,080 cases force
28 points on a single triangle by direct joins. This decision concerns the
frozen five placements. The underlying Bose specimen 185 can have different
choices of hosts.

For completeness, write G for the fixed projective support line and h for its
known defect direction. Its vector host can be any of the 121 vector
three-spaces through G. The classification proved in PROJECTIVE-TRIANGLE.md
leaves nine choices for the third cyclic vertex a outside G, three for the
other vertex v in G minus {h}, and four ways to orient the other defects.
The five-host nonshort directions outside G cannot belong to a new host.
Two distinct vector hosts can share only short directions. The new native
quadrangle must be compatible with the existing short cap. The original
vertical direction cannot lie in this host, since a coset would then contain
at least two complete vertical lines of the nonvector Bose plane. Their
intersection would have at least six points, forcing equality of the planes.
These necessary exclusions leave the 270 unsigned choices before assigning
the four signs.

Run `python verify-exact-one-host-185.py` using only Python's standard
library. This verifier generates all 121 distinct three-spaces through
each of the 31 possible seed supports, checks the 31 candidate counts,
regenerates every signed choice for orbit 24 and independently closes its
specific witness triangle until it obtains 28 distinct points. The machine
certificate is `exact-one-host-185.json` and the replay receipt is
`exact-one-host-185-receipt.json`. To regenerate the witness seeds using
the C++ search, run `python exhaust-one-host-185.py`.
