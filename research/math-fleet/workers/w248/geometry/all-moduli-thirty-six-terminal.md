# Actual signed terminal descent through 36 at every modulus

**Theorem.** For the original signed S,T word metric of SL₂(ℤ/n), n≥4, if the last nonempty sphere has at most 36 elements, its predecessor is at least as large.

For even n, reduce to SL₂(F₂) acting on the three nonzero vectors. Both marked generators induce transpositions, so the parity of the shortest distance is well defined. All four marked edges of a terminal point land in the previous layer and each previous vertex receives at most four. Count the marked directed incidences with multiplicity.

For odd n=5,7,…,57 the attached direct four-matrix walk verifies the terminal inequality, including those levels with more than 36 endpoints. Assume henceforth n odd, n≥59, and f≤36. Let F be the original terminal sphere. Its closed bilateral marked neighborhood is contained in F and the preceding layer. We give at least 2f distinct vertices there. The two existing 34/36-point proofs supply the unit-sheet count; the new arguments cover all nonunits at arbitrary composite n.

## Why the unit-sheet arguments hold over ℤ/n

At an invertible nonzero lower-left coordinate c set x=a/c, y=d/c, h=c⁻². Invertibility is all that is needed to write b/c=xy−h. Left/right translations give the ordinary n×n square grid in these variables. The signed and inverse symmetries give the equal opposite sheet and the two actual involutions (x,y)↦(−x,−y), (x,y)↦(y,x). Since n is odd, 0 is the only negation-fixed grid vertex and c differs from −c. The rotated marked-normalizer argument excludes both axes whenever h=±1.

All lattice lifts in the [36-point proof](prime-thirty-six-terminal.md) use only the torus side length n≥59. The scalar comparisons in the forced twelve-point configuration use that 2 is invertible: coincidences among ±(h+1),±(h−1) force h=0,±1 or 2=0, while a preferred outer coordinate forces h=0 or ±2. The relevant equality cases explicitly exclude these. The full symbolic signed-matrix computations of the five remaining shapes involve linear coefficients 0,±1,±2. The two possible nonzero slopes are units modulo every odd n, and the exceptional doubled parameters are distinct integers in [−24,24], interval length less than n. The finite proof therefore carries over verbatim to every odd n≥59. It gives at least 72 closed targets immediately if any unit sheet contains at least 13 sources. Otherwise each unit sheet separately doubles its sources and, when c²=±1, leaves the target row x=0 unused as in the [34-point proof](prime-thirty-four-terminal.md).

## The nonzero nonunit sheets

Write g=gcd(c,n)>1, L=n/g≥3. Consider an orbit of the bilateral translations T^i M T^j with fixed c. Its top-left and bottom-right entries range in fixed residue classes modulo g. The element M has gcd(a,g)=1 by determinant one. The distance-preserving signed markings take (a,d) to (−a,−d) at the same c. These two marked translation orbits are distinct, since equality would imply g|2a, impossible at odd n. Negating the entire matrix gives another two equally populated disjoint orbits with lower-left −c. Thus any occupied orbit with k terminal sources has four disjoint copies, each with the same k.

Within one such orbit partition the k sources by their top-left entry, into r nonempty rows. Every nonempty row has at least k_row+2 closed right-translation targets, since right T is a disjoint union of cycles of length n, far larger than k≤9. (On a cycle, each nonempty proper subset with at least two missing sites gains at least two sites under its two neighbors.) In the cyclic ordering of the possible rows under left T the period is L≥3. When r=1 a whole disjoint neighboring row supplies k new left-translation targets. When r=2 each occupied row has at least one unoccupied adjoining row; translate the larger row injectively into such a row. Consequently any k≤6 doubles inside the orbit: r≥3 gives k+6, r=2 gives k+4+ceil(k/2), and r=1 gives at least 2k. These counts remain disjoint between different orbits.

If k≥7 the same estimates give at least k+4 grid targets on each of the four orbits. Further, all 4k sources have distinct left-rotation images strictly outside BOTH lower-left sheets ±c, since the new lower-left entry equals the old top-left entry, coprime to g. Thus these four orbits alone have at least 4(k+4)+4k=8k+16≥72 distinct closed targets. This settles the whole comparison as soon as such an orbit is present. Otherwise every nonunit orbit doubles separately without using any other sheet.

## The zero sheet at composite levels

For c=0 one has d=a⁻¹. If a≠±d, the signed/inverse symmetries give four distinct cosets with top-left values ±a,±d and equal k≤9. On each coset the five allowed closed translation displacements are B={0,±a,±d}. For the k occupied upper-right entries A, one has

    |A+B| ≥ min(k+4,9).

In fact, if A+B is aperiodic this is Kneser's inequality with trivial stabilizer. If A+B has a proper nontrivial stabilizer H, it contains at least three H cosets: 0,a,−a have distinct images in every proper odd cyclic quotient since a is a unit. More precisely choose any b∈A and use b+B⊆A+B. Each such coset contains at least three residues. Full stabilizer gives size n. The stated bound follows. For reference see M. DeVos, [A short proof of Kneser's addition theorem for abelian groups](https://arxiv.org/abs/1303.3539).

Thus for k≤4 each of the four cosets doubles inside itself. At k≥5 the four cosets give at least 36 distinct translation targets. In each of the four sheets with new c′∈{±a,±d}, a further k left-rotated points have top-left zero and k right-rotated points have bottom-right zero, with at most one coincidence (at fixed unit c′ determinant one fixes the unique point with both diagonal coordinates zero). Altogether the four zero-sheet cosets alone give at least 36+4(2k−1)≥72 closed targets.

It remains to include c=0,a²=±1. For each such source use the source and its own left-rotation image. These marked images are all distinct and have x=0 in their respective protected unit sheets, rows reserved above. The other small zero cosets used only their own c=0 locations. Thus all the individual doublings add unless one of the heavy cases already supplied 72 vertices. This proves the theorem.

The all-level conclusion here is solely the *terminal* adjacent inequality under the indicated exact signed population cap. The complete signed unimodality conjecture still requires the middle ranks and possibly larger terminal populations. Sources of the underlying uniform prime-grid argument are W248 d876dcec167db9f62e2b99916a7e6414ccc94039 and 463abe5dbeee02de6c6e0f8199ba806e1eed7b07.
