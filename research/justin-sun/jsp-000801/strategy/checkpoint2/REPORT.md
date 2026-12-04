# Exact two-row specialization for 18 odd integers

No prize solution or Lean proof was found. The result in this checkpoint is a necessary structural condition for an 18-element odd obstruction of dimension five, a necessary part of one possible 64-element counterexample. Independent verification of every program below has not been completed.

## Statement

Suppose O has at least 18 distinct positive odd elements and contains no dissociated six-set. Let D be any dissociated five-set of O and normalize its entries by their common odd gcd. Every element of O is a signed sum on D, so the same gcd scales the whole set. The rational span R of zero rows on D with integral coordinates bounded in absolute value by three has dimension at least three, subject to the finite exact computations in this checkpoint and the earlier bounded extension check.

The preceding checkpoint excluded dimensions zero and one. A second implementation, check_rankone.py, works in four signed quotient coordinates, constructs graphs from all 64 subset sums, and gives proper colorings with at most 12 colors for all 18 one-row cases. The explicit color assignments are in rank_one_colors.json. They suffice to exclude a 13-clique. The earlier C++ maximum-clique calculation reported the sharper value 11 for every graph.

## Assuming dim R = 2

Each exterior value of O can be given a nonzero projective ternary label on its five basis points, with support three or five. Distinct integer values require distinct labels up to sign. Every two selected exterior labels must form a dependent six-set with every four chosen basis columns. The resulting equations have coefficients of absolute value at most three, so they must all vanish in the rational quotient by R. This last step depends on R being the full span of the small rows. A generic pair obstruction on a plane does not exclude specializations where new small rows are available.

Normalize one primitive row by reorientation and permutation of the basis as in the one-row computation. There are 18 possible shapes. A second independent row can be chosen primitive with even coefficient sum and maximum absolute entry two or three. The loop normalizes its first nonzero coefficient to be positive. The 3,960 such rows and 18 choices for the first row yield 50,858 distinct primitive Plücker vectors before full coordinate symmetries are removed. Of these 49,425 keep the five basis columns dissociated in their generic quotient. The graph test retains 1,514 coordinate presentations. Quotienting by simultaneous coordinate permutations and signs leaves 179 plane orbits. The code considers every one of the 120 permutations and 16 independent sign choices modulo a common coordinate sign. The order-two sign of the Plücker vector is also normalized.

The normalized wedge identifies its rational row plane. For an odd primitive basis D in its kernel choose indices a,b with odd primitive Plücker coordinate q_ab. Express D_a and D_b in terms of the three other coordinates. Since all five weights must be odd, both sums of the corresponding coefficients are odd modulo two. odd_planes.py performs this test on the primitive wedge. The original two integral rows, canonical primitive wedge, parity decision and orbit ID for each orbit are in odd_plane_orbits.json. Exactly IDs 1, 2, 3, 11 and 18 pass. The coordinator also independently tested the original two integer rows by direct dynamic programming modulo 32.

## Hyperplane specialization

For each of the five feasible orbits write the three free coordinates as parameters. The engine planesolve.cpp represents every basis and label as a vector in three integer coordinates. The odd pivot provides an odd common denominator, so the parameters are all 2-adic units in any actual realization after a common odd scaling.

The pair graph in these orbits has 54, 1, 3, 2 and 6 cliques of size 13, respectively. Fix each entire clique, giving 18 formal points. With two or fewer exterior points every six-set under consideration is already dependent by construction of the labels and pair graph. The engine tests every other six-set in deterministic order until it finds one with 64 distinct projected subset sums. A realization must then annihilate one of the nonzero ternary sums on that six-set. It branches on every unoriented primitive such sum. A first normal whose primitive coordinate sum is odd has no all-odd parameter solution and is discarded. In a plane orthogonal to a row w, projection v to w cross v has kernel the line spanned by w and preserves exactly the required generic equalities. Forced antipodal coincidences, zero points and dependent bases invalidate a branch.

In each remaining two-dimensional branch the same search finds a second unblocked six-set. The explicit line directions are all nonzero cross products of the first normal with a ternary sum on this six-set. No positive-dimensional feasible branch survived. The version before the first-normal odd-sum check had two families that fail this necessary parity test. For each surviving integer line the basis is normalized to distinct positive odd coordinates of gcd one, and duplicate occurrences may be combined. Any actual integer witness at rank two must occur on a listed line in one of the five branches.

The resulting 3,281 distinct primitive odd candidate bases included 645 dependent bases and 2,552 already covered by the preceding exhaustive basis-maximum-63 run. The other 84 were tested against their full possible odd signed spans, independently of which clique generated the line. None extended to an 18-element odd set without a dissociated six-set. The largest entry of any remaining valid basis was 85. The source, 10,786-line trace and last check are planesolve.cpp, planesolve_odd.log, verify_lines.cpp and verified_lines.log.

Generic tests with three or four exterior labels are auxiliary. No odd-feasible orbit supports a 13-set in its generic three-exterior test. This forces a third relation with supnorm at most four if starting from the two short rows. The specialization argument above is stronger.

## A separate four-row exclusion

If the primitive basis admits four linearly independent relation rows whose squared Euclidean norm is at most ten and whose types belong to (0,0,1,1,2), (0,1,1,2,2) or (1,1,1,1,2), the cofactor bound gives every entry at most 100. Oddness reduces the endpoint to 99. veryshort.cpp checks all 2,112,298 primitive increasing positive odd five-tuples through 99 against the 440 signed projective rows of these types. Among tuples both dissociated and of row rank four, 8,136 are covered by the earlier maximum-63 run. The remaining 338 were checked on the full signed span, with zero 18-element witnesses. This excludes only the stated four-row regime.

## Reproduction

Use g++ -O3 -march=native -std=c++20 on each C++ source. The preprocessor includes in rowhigher.cpp, planesolve.cpp, veryshort.cpp and verify_lines.cpp require smallrows.cpp or quotients.cpp alongside them.

- Run python check_rankone.py for the independent color assignments.
- Run rowhigher 2 plane_orbit_rows.tsv, saving stdout as rowhigher2.log. Its optional output lists the original pair of rows followed by its canonical primitive wedge.
- Run rowhigher 3, rowhigher 4 and rowhigher 5, saving the matching logs, then python odd_planes.py.
- Run planesolve rowhigher2.log, saving stdout as planesolve_odd.log. Run verify_lines planesolve_odd.log to replay the explicit basis checks.
- Run veryshort for the norm-10 four-row regime.

The generator and final replay commands above completed with exit status zero. planesolve_odd.log uses an exact parameter list that can be deduplicated and checked separately. The rows with rank three or four at supnorm three have not been globally decided. No finite exclusion here implies the conjecture at all cardinalities.
