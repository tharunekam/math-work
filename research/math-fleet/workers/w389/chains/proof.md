# Opposite packet chains

For four ordered points, equality of the first and last triple colors forces the other two to have that color. Induction on the difference between endpoint indices then upgrades the consecutive-triple chain condition to constancy on every triple in the chain.

If two such chains have opposite colors, common endpoints and all points between those endpoints, an interior point common to both would give both colors to the same triple. Their intersection consists exactly of their endpoints. Inclusion–exclusion gives `(A ∪ B).card + 2 = A.card + B.card`. The joined 4+4 and 5+3 alternatives in our registered finite cases therefore each exhibit six distinct points. This is a statement about the ordered triple-coloring model. The ambient geometric realization used by the root problem is a separate implication.

`ChainPoints.lean` imports the native-verified E107Geometry module at d08dc3775a276c8a12f137c4dcd04ba663e53c65. The unchanged upstream root asks for all polygon sizes. No new filing is attached to this corollary.
