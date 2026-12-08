# Fifteen-vertex signed score 248

The explicit rows and hole triples in `witness.json` give E269, A78, H21. Check every triple and four-set with `node -p "require('./verify.cjs')(require('./witness.json'))"`. The `word` gives the fifteen-vertex repeated-sampling word over the E268 parent in `basis/witness.json`. Equal-letter triples receive the usual clone values, and `clone.cjs` can reconstruct the output directly. The lower bound 248 follows directly from the physical certificate independent of the search.
