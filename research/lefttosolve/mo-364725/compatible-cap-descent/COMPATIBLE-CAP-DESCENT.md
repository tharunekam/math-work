# Compatible cap completion for exact physical descent

Generation 12, run mo364725-resume-20261206t0705z. Parent a1c09e4f9cb043f33939629b84628402469aeb05.
Scope: mathematical sufficient condition for an exact physical pair and algebraic Lean candidates, not the unrestricted original or a stock-accepted registered step.

## Augmenting the residual instead of requiring the original inactive family to be exact

Take consecutive physical signed boundary restrictions A,D with im D=ker A integrally. Use an independent physical row projection as in EXACT-RANK-FIFTEEN.md (0744ecae5b854363f8b45174c57aadcacc31abf2). Preserve the sharp rank-twelve arbitrary-restriction counterexample at 84333f09e8ed2edbd323e69c974ea834efdc4138 (strict witness run 47540822662). The initial marked-row theorem at eff3fa89e0637cbcaf576640b0dc51ddb7d6cc5e passed strict run 47538492985; it does not supply the original conclusion.

Select an independent lower row r. Split the middle coordinates into G (not containing r) and H (containing r) and upper inputs into inactive P and active Q according to their H boundary. Write L y = (D(0,y))_H. Let B be a map whose columns are additional literal physical upper boundaries supported in G and individually killed by A. They need not be actual upper labels of the original D. By full integral exactness they are in im D, so this is not a rational enlargement of the kernel.

The enlarged residual boundary has image im D0 + im B. It equals ker A_G precisely when for each y in ker L there exist z,s with D(z,y)=(B s,0). Indeed if residual exactness holds, express D(0,y) as D(z0,0)+(B s,0), then subtract D(z0,0). Conversely lift (g,0) using full exactness to D(z,y); subtract the indicated D(w,y) to give D(z-w,0)=(g-B s,0). All added columns lie in the kernel, so equality follows. This also works when the cap relations are given by an additive family whose projections span ker L, without assuming a third exact boundary.

## Compatible chords and local cap test

An arbitrary physical upper U is compatible iff its restricted middle boundary is killed by A. For each retained lower row s contained in U there are exactly two intermediate middle faces, and their ambient signed incidences cancel. The restricted composite is zero at s iff both intermediate faces are retained or both absent. This gives an exact local compatibility test.

One may first enlarge D by all compatible physical uppers (without changing its image). The active graph then has edges for all compatible upper labels containing r with both H endpoints retained. Equivalently one may triangulate an integral cycle using extra compatible chords and cancel the chord terms before the algebraic argument. Every triangle on r+a,r+b,r+c has an ambient cap W=r union {a,b,c}. Its three active upper faces correspond to deleting a,b,c. If they are compatible, and every inactive face W minus a vertex of r has compatible restricted boundary, the full ambient boundary-square identity expresses the triangle boundary's G component as a signed combination of inactive physical upper columns. These can be added to B, even when not present in D. Thus any integral triangle filling of a link cycle by such caps provides an enlarged residual preimage. In particular a chordal compatible supergraph containing the original active graph, with each triangle satisfying this cap test, suffices. The signed integral cycle decomposition into simple cycles and recursive chord splitting introduces no division.

A useful purely local sufficient test for compatibility of the inactive cap faces is: every retained lower row s contained in W meets {a,b,c} in at most one vertex. At s the three elements of W minus s label the three possible intermediate middle faces. At least two of those elements lie in {a,b,c}; the corresponding two active upper compatibility equations equate two distinct pairs of the three middle membership bits. Hence all three bits agree, so each inactive upper is compatible at s as well. Rows not contained in W have zero composite on these uppers. This test is sufficient, not necessary. The same argument applies to independently projected retained rows since the projection preserves the kernel.

The enlarged residual is again a literal consecutive exact physical pair. Its rank is at most rank A minus one. The ordinary active incidence forest gives a full-rank unit for the projection D_H; the previous coordinate quotient/physical chamber lift works with the enlarged residual because its column lattice A_G is unchanged. Consequently the compatible-cap criterion suffices at rank 16 using the mathematical exact rank-15 theorem, and permits repeated descent under successive compatible-cap criteria. It is not established that every registered component meets this criterion.

## Explicit nonchordal six-vertex example

Use all edges and triangles on six vertices, row r=3. The actual ten upper labels in CHECK.json yield an integrally exact original pair: rank A=rank D=10, AD=0 and a signed unit maximal minor of D. Its active link has four vertices and four edges in a chordless cycle, while the inactive boundary has rank six and the residual kernel rank seven. Thus actual residual exactness fails.

Two ambient caps 31 and 55 with weights 1,1 cancel the absent chord 23. The primitive active cycle has coefficients (1,1,1,-1). The resulting fill uses inactive columns 29,30,53 and the missing compatible upper 54, with coefficients (1,-1,1,-1). Adjoining just 54 yields a unit residual rank-seven minor and restores integral exactness. Neither ambient cap needs to be part of the original consecutive pair. The example establishes the strict improvement over requiring the original active graph to be chordal or the original inactive residual to be exact; it is not a higher-rank physical census or an original solution.

## Execution receipt

Node v22.16.0, two local executions: node check.js > CHECK.json; node check.js | diff -u CHECK.json -; exit 0 for both. Integer elimination and Bareiss determinant, no floating rank. Source SHA256 051aeefd42ea153e5df8f59ccd1f7b109c348f4f3267691f4a30594994b4165b; output SHA256 180df66d91a3b968be376da6e063795e2c40977673a3be2178cf5051bb864e3f. Source Git blob 90683e1d0b3c35ea9004f1ae138b267501e3fee4, output Git blob 69a31acdefcac53c27f283e5330c76298c808e64.

Four Lean candidate declarations formalize the algebraic criterion, cap family sufficient condition, and two-test membership lemma. The graph geometry and rank application are mathematical only. Local Lean is unavailable. Separate strict workflow pins Lean 4.33.1 and the prior formal-conjectures/Mathlib revisions, checks fresh-import axioms and the exact Node replay; no stock verdict or standard-axiom claim before actual execution.
