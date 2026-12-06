# Exact integer dual certificates for 136 further ten-defect classes

The 153 unknown old-row classes in pg-ten-old-screen.stdout.bz2 represent 594672 labelled masks. The LP solver is used only to propose nonnegative integer row weights. For each seed, enumerate residual old five-sets R (in ascending point-mask order) and all 234 noncollinear old triples. For each proposed vector w and integer bound B, independently check by exact Python integer sums that every triple t satisfies sum_{R containing t} w(R) <= B, and that sum_R w(R) > 15 B. A hypothetical old-row cover by E would imply sum_R w(R) <= sum_{t in E} sum_{R containing t} w(R) <= |E| B <= 15 B. This contradicts the certificate. Overcounting covered rows is safe because all weights are nonnegative. Floating-point feasibility, optimality and rounding are NOT proof premises. The compact archive uses unsigned little-endian integer weights of fixed byte-width per vector, encoded as base64; every encoded vector was decoded and checked again before reporting exclusion.

Actual final stdout summary:
```
{"certificates":136,"excluded_labelled":554970,"unresolved":17,"unresolved_labelled":39702,"max_width":2,"max_bound":4097}
```

Python / SciPy 1.17.0, command OPENBLAS_NUM_THREADS=1 python ten-old-dual-compact.py ten-old-screen.stdout > ten-old-dual-compact.stdout, exit 0. Source Git blob 3722f6b53d899f203f79848796405ed1ef6efe4f, SHA-256 6e50d236652946a53192da2430cc99163ee475864990dcb21df98ac382becba0. Complete actual stdout 36205 bytes, raw blob 1f7c1d4e37b4f8e49454a533a31ad2d4afc9fdcc, SHA-256 207c937b8fa880096ad75e093f74de116b613b47609371976ca396c15501d4bf. Lossless archive blob ca9a1ce4d7a9dc0ff1bce7a47fbce036d9c4b8a8, SHA-256 92c78c45eac59e26703d57c464bdd8dd943a086798522415ec34120beed3a554.

An exploratory large-weight LP pass also exited 0 and returned 136 exclusions, with raw stdout SHA-256 4741bf3713319ddcc2b5537c28f23f46ed8d321760d60383876f0be55bb144c2. That exploratory output is not separately archived here and is not used as proof evidence; the final complete compact run supplies all certificates.

Combined with the widened exact old-row screen, 300 of 317 hereditary orbits are excluded. The remaining 17 represent 39702 labelled masks; none is declared feasible. All must still be treated as possible. This is native exact-integer verification of the displayed certificates, not Lean kernel registration or an unrestricted density result.
