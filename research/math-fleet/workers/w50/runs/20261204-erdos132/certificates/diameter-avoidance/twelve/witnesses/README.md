# Exact row identities for all 5,092 observer representatives

Each JSONL record is [chart, word, target, D, weights]. An integer triple denotes a polynomial of degree at most two in the cubic generator for the heptagon. Hexagon triples have zero linear and quadratic coefficients. The generator satisfies t³ = 5t² − 6t + 1.

For each of the six monomials in the unknown radii, the record certifies D times the indicated target coefficient equals the weighted sum of the original thirteen physical row coefficients. D is nonzero. Every row vanishes at a physical observer and every target is nonzero under the corresponding five-colour hypotheses. The identity gives the contradiction by direct substitution. Weights use zero-based row indices in the order of CappedStar.constraints.

Run `python sparse_star_witness.py ../CappedStarBank.lean regenerated.jsonl` from this directory. The independent substitution step checks all six coefficients after constructing each relation. Then `cmp regenerated.jsonl sparse-star-certificates.jsonl` checks the archived output. The SHA256 of the archived JSONL is 6ab13e522c8512e27d27aa0a5691ef1e400f3d5222d0f58c56f64dc673020459.

The largest integral coefficient uses 79 bits. Each relation has at most six nonzero row weights. This is an exact arithmetic replay. The canonical twelve-site Lean assembly has a separate native verification gate.
