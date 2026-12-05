# Fifteen equally weighted colours

The largest ordered triple density of a tetrahedron-free fifteen-colour template is **1875/3375 = 5/9**, using the exhaustive ordinary-parent generation and direction bounds in this run. Each point of the weight simplex with coordinates in fifteenths also satisfies this bound by cloning. The cyclic 5,5,5 construction attains it.

## Fourteen-colour premise

Write E for the number of ordinary triples, A for directed pairs, and B=2E+A. The fourteen-colour results establish B≤506 when E≤218 and B≤505 when E=219. The finite ordinary upper bound is 220. The 286 supplied optimum skeletons at E=220 all satisfy B≤505. The sibling directory uniform-fourteen/historical-coverage contains a separate coverage audit: the 286 masks realize pairwise distinct isomorphism types, and Markström's published census reports exactly 286 optimum types. The later native ordinary generation over all 13,715 parents independently gives exactly the same 286 classes, as documented in ../uniform-fourteen/RESULT.md.

In every fourteen-colour case it follows that **6B+E≤3254**. For E≤218 use 6·506+218=3254. At 219 and 220 use 6·505+220=3250.

## Deletion argument

Given a template on fifteen colours, write Bᵥ,Eᵥ for the score and ordinary count after deleting colour v. Each ordinary edge survives twelve deletions; each direction survives thirteen. Consequently Σᵥ(6Bᵥ+Eᵥ)=12·13E+6·13A=78B. Therefore 78B≤15·3254=48810, which gives B≤625 by integrality. Three times this score is the numerator of the ordered density. The balanced witness has 275 ordinary triples and 75 directed pairs, hence B=625.

More generally, let m≥3 and N≥m. For a uniformly random m-subset S, an ordinary triple survives with probability p₃=(m)₃/(N)₃ and a direction with probability p₂=(m)₂/(N)₂. Thus the expectation of B(S)+2(N−m)/(m−2)·E(S) is p₂ B(N). For integer cardinalities, this is a double-counting identity, requiring no randomness assumptions on the template.

## Checks

Run `node check.mjs` in this directory. It checks every one of the 50625 ordered quadruples of the fifteen-colour construction, the deletion arithmetic, and an independent threshold check on all 8 supplied 275-edge and 280 supplied 274-edge representatives. The universal deletion argument already covers these two cases. The finite fourteen-to-fifteen argument and the external census are separate from the fully general limiting problem in Erdős 712.

## Equality classification from the exact fourteen-colour bound

The ordinary upper bound E≤275 follows from twelve-fold incidence of each fifteen-colour ordinary triple and the fourteen-colour upper bound 220. Summing Bᵥ over all deletions gives 24E+13A=13B−2E. The sharp local bound in ../uniform-fourteen/RESULT.md gives 13B−2E≤15·505=7575. If B=625, then E≥275. Consequently every maximizer has exactly 275 ordinary triples and 75 directions. On the eight enumerated ordinary maxima, maximizers/check.cjs finds 283 direction assignments and exactly sixteen isomorphism classes. Each is a complete multipartite Fon-der-Flaass complement and attains its maximum even over arbitrary weights at the uniform value 5/9. All 865,980 direct multiset checks and the orbit sizes are in maximizers/receipt.json.

The global conclusions use the explicit ordinary input coverage assumptions recorded in ../uniform-fourteen/RESULT.md, including the 4,974-parent generation of all 13,577 size-173 classes.

The upper bound B≤625 and the equality implication E=275,A=75 now also follow using only the independently generated fourteen-vertex classes. The classification into sixteen orientations uses the separate eight-family fifteen-vertex roster.

## Complete native ordinary equality input

Every one-vertex deletion of a 275-edge family on fifteen vertices has exactly 220 ordinary edges, since the fifteen deletion sizes sum to 12·275=15·220 and none exceeds 220. The independent ordinary275-generation checker enumerates all extensions of all 286 independently obtained ordinary fourteen-vertex maxima. Its 302,340 search calls yield twenty labelled links over twenty parents. Applying the twenty explicit vertex permutations and comparing all 455 triples maps their outputs to exactly eight distinct ordinary fifteen-vertex families. Each has compatible arc maximum 75 and an explicit attaining assignment. Consequently the coverage of the eight ordinary families, and hence the sixteen isomorphism classes of uniform maximizers, is independent of historical enumeration completeness. The native receipt and source are in tree `25e7cd4913893b3858d072c2c0aebe2640206d1c`. Run `node check.cjs` in ordinary275-generation for an independent replay.
