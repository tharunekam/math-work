# Exact fourteen-site maximum for eight norms

Among finite subsets of Z₇[i] pairwise distinct modulo 7, the maximum size subject to **at most eight distinct squared norms** is 14. Together with FEW-NORMS.md, the sharp maxima for budgets 1–8 are 2,4,5,8,9,9,12,14.

Fifteen sites have to realize all six nonzero norm residues since a set with at most five residue classes has at most 14 sites already in F49. At most eight true norms over six classes leave at least four unsplit residues, meaning every pair of that residue has exactly one true norm globally. Under F7× multiplying all norm classes, the fifteen four-element subsets fall into precisely the orbits represented by 3456, 2456, 2345. Every norm class is present, so an occupied 1-edge can be fixed at the sites 0 and 1 after scalar normalization; the other sites keep distinct residues. TWENTY-SINGLETONS-style equations here use only these four unsplit classes. FIFTEEN-SINGLETONS's executable tests consistency modulo 49 by Gaussian elimination and exhaustively rules out every 15-site extension. Runs used 59,475, 53,039 and 77,924 backtracking nodes, respectively. Norms in the remaining two residue classes are completely unrestricted in this upper test.

The lower witness is the integral square [0,3]² minus (0,3) and (3,3), which realizes eight norms 1,2,4,5,8,9,10,13. The exact 91-edge histogram and coordinates are in the receipt. All sites survive as distinct residues.

Reproduce with `node fifteen-singletons.mjs`. No real-Euclidean realizability or assumption on a signed rotation group is needed for this bound.
