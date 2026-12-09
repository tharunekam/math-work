# Eleven-site cap boundary: two affine orbits, both rare
Parent 5eae58bd424162634c86bbb3d59eea335eb3a407. Independent W50 valuation support, no ownership mutation and no root publication.

Under the same integral split chart, unit Gram determinant and injective normalized residue palette contained in F9* hypotheses as the parent, a physical eleven-site cap must appear in the exhaustive anchored search after choosing two sites and translating/scaling to 0,1. Its norm-plane points z correspond to (z,z^9). The rank obstruction excludes a prefix only if its active Jacobian is full column rank and its mod-9 lift system inconsistent. For arbitrary ramification, a nonzero first correction of valuation <v(3) would yield a nonzero kernel vector, so this obstruction is sound. The cap filter is exactly absence of distinct x,y,z with x+y+z=0. The earlier rational-plane bound and triangle-branch closure are separate dependencies, not reproved here.

New C++ census (based on prior polynomial implementation, not an independent full census):
bad 13278049 leaves 132 nodes 1 70 2407 53307 755755 390056 103712 32177 5432 132
hist 7 0 0 132

Each surviving leaf has seven realized labels, full active column rank 29, and consistent mod-9 equations. Canonicalizing over all ordered pairs by z -> (z-a)/(b-a) gives exactly two affine classes:
(0, 1, 3, 5, 10, 23, 27, 29, 34, 43, 57) count 110 hist [4, 4, 4, 4, 11, 11, 17]
(0, 1, 3, 11, 14, 35, 39, 43, 56, 65, 71) count 22 hist [5, 5, 5, 5, 5, 15, 15]
Multiplication of z by a nonzero scalar multiplies norm by its nonzero F9 norm, so frequency multisets are invariant. Thus the two classes have six and five rare distances respectively (threshold 11). No physical lift with this residue specialization at n=11 can be a counterexample. Even without the frequency census seven distinct labels and 55 edges allow at most floor(55/12)=4 frequent labels. Together with the prior order >=12 exclusions and stock five-through-ten proof this closes the rarity claim *conditionally on this specialization*, not the unrestricted theorem.

Separate dense Python elimination uses increasing pivots, recomputes edges and field tables, and starts each leaf with digit representatives in Z[t]/(t^4+t-1). At each of five successive scales 3^k (k=1,...,5), the residual quotient is integral, the normalized Jacobian has rank 29, and the correction system is consistent for all 132 leaves. Hence all admit congruence solutions modulo 729. This does NOT show a characteristic-zero solution, let alone a positive Euclidean embedding. The higher-order test did not eliminate either class. The boundary is a rarity closure, not a realizability exclusion. No improvement to the conditional cardinality upper bound 11 is claimed.

Reproduce from this checks directory:
g++ -O3 -std=c++17 f81_cap11_census.cpp -o /tmp/w50cap
/tmp/w50cap > /tmp/w50cap.out
python w50_hensel.py /tmp/w50cap.out
python w50_orbits.py

Local SHA256:
C++ d98c7537b56e17beade19a4339e5c74a396e3a2c5ade157e9469047da7ae5dcd
C++ stdout 4809798659c5460a6308f85a40d48de19323ea04e445e868d94330fef4e029c3
Hensel script 8e59b2fe1fe71f817fcc5033c8db0f01f6b9285927bdc15a5b22e25e9fd122d7
Hensel stdout d140700d741e17d96cdbad6fefbd0c34f7f43a7a7f5db4b53bdcdb7aa7123187
Orbit script c7b4e6d644da639992efac02ed8e03ff0fb0f13d2c0a555753574145435cfc0f
Orbit stdout 827fd5ad91bebee2981a43e1b752ca3a16c361c52efddc23fe2fb2299ad5e24c
Remote source blobs match local git hash-object: 7554f048499008d2108b49688d759c1d5bc601d7, 66ba2049e92eeca4c162ad889b6098aabf8df2e2, b29b1cb062aff4801762a76d7005238846604ff7.

Reconciliation: live operations generation 3 lease through 2026-12-09T06:03:46Z, worker checkpoint 92cfdde3c36bd5cb6b09f53f98344076462003c5; legacy control updated 03:08Z no matching record. Both guides read. Canonical 6e3fe1884c2d18c03764dcb8dbd1d3f6daf75244 and fork aeae35a924b276e0388bdf02dad4360d003d66b9 exact root proof reads 404. Comparisons since preceding evidence 883/666 commits, both capped 300 paths, several child proofs added. All-author title search 19 open matches, no exact root title; not a complete changed-path audit. Signed site and queue unavailable. W116 operations hold remains; manifest read, no publisher enrollment match, submission head exact 37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8; PR 206831 open. Individual archive bytes not rehashed and exact changed files of competing PR not freshly inspected. No filing attempted.
Native provider 47717898983 success, 48134849516, 48158284758, 48167687532, 48190538413, 48190538104 queued; 48201608449 and 48208899411 cancelled older jobs and queued canonical replacements. 48157778928 queued. No new compiler diagnostics. Local Lean unavailable. New census and lifting arithmetic not kernel-certified; valuation existence for arbitrary real configurations not established.
