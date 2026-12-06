# Three-offset abelian bipartite graphs: exact dyadic-cycle criterion

Independent auxiliary research, 2026-12-06. This is a support handoff for the Erdős 64 graph lane, not a claim on W405's registered statement, W402's two-deficit statement, or any other live worker's proof. The owner can integrate this disjoint directory. The existing W405 official candidate, branch, and checker remain untouched. Credit WispiANt's prior reduction and Daniel Garcia's earlier computation (arXiv:2609.04686); no literature novelty claim. The mathematical result below has a handwritten proof and an independent finite regression test; no Lean kernel acceptance.

## Exact theorem

Let A be an abelian group and 0,a,b three distinct elements. Form a bipartite graph with vertices L_x and R_x for x in A, with edges L_x--R_(x+s) for s in {0,a,b}. Write N(u,v)=max(|u|,|v|,|u+v|). Then this graph has no simple cycle of length 4 or 8 if and only if

    u*a + v*b != 0
    for every nonzero integer pair (u,v) with N(u,v)<=4.

The statement applies also to infinite A.

### Necessity of the relation for a cycle

A cycle of length 2k, k=2 or 4, can be encoded by alternating plus and minus edge labels from {0,a,b}. Its closure implies that the sum of its k plus labels equals the sum of its k minus labels. Let u and v be the net multiplicities of a and b. The net multiplicity of 0 is -u-v, so the sum of the positive net multiplicities is N(u,v)<=k.

It remains to rule out a zero net-multiplicity vector. A simple cycle never has equal adjacent labels, including across the end of the cyclic word, since that would immediately retrace an edge. For balanced multiplicities, if the plus labels use at most two distinct labels, so do the minus labels. One label is impossible by nonbacktracking; with exactly two, some successive plus labels differ, forcing the intervening minus label to be a third label, contradiction. This already handles k=2. For k=4 with all three plus labels used, the multiset is A,A,B,C (capital letters here denote labels, not group elements). Up to rotation, reversal and exchange of B,C, the cyclic plus order is A,A,B,C or A,B,A,C. In the first order the minus labels between differing successive plus labels are C,A,B, and the remaining minus label is B or C, so A occurs only once rather than twice. In the second order all four intervening minus labels are C,C,B,B, so A is absent. This rules out the balanced case, proving the forward implication from existence of a cycle to existence of a short nonzero relation.

### Sufficiency of a short relation for a cycle

Choose a nonzero relation of smallest norm t<=4. Distinctness of the three offsets excludes norm 1. Regard its net multiplicities as (-(u+v),u,v). Their positive entries total t, and their negative entries total -t. Make a closed alternating walk by taking the positive label multiset on the plus steps and the negative label multiset on the minus steps, in any order. Their supports are disjoint. Each proper nonempty same-side return would give a nonzero relation of smaller norm: the intervening walk has equally many plus/minus steps, fewer than t of each, and no cancellation of net multiplicities because the supports are disjoint. This contradicts minimality. Hence the walk is a simple 2t-cycle. If t is 2 or 4 this suffices.

For t=3, the positive or negative support has one label, since there are only three labels. Reverse the signs if needed. Translate all three offsets by a common element (which just relabels the R-side) and permute their names. We can thus write the relation either 3a=0 or 3a=b: in the first case the negative multiset is three zeros, in the second it is two zeros and one b. The renamed graph is still of the same form with distinct offsets. Absence of norm-2 relations persists under these operations, because they preserve the total of the positive net multiplicities.

If 3a=0, a has order three. Then b is outside <a>, since b=0 or a violates distinctness and b=2a gives a norm-2 relation. The following is a simple 8-cycle, listing the left and right vertices alternately:

    L_0, R_b, L_b, R_(a+b), L_a, R_(2a), L_(2a), R_0, L_0.

Every successive edge has an allowed offset. The left coordinates 0,b,a,2a are distinct; the right coordinates b,a+b,2a,0 are distinct, by b not in <a> and a of order three.

If 3a=b, the order of a is at least seven or infinite: orders at most three contradict distinctness (order one is excluded by a != 0); order four gives a+b=0, order five gives 2b=a, and order six gives 2b=0, all forbidden norm-2 relations. The simple 8-cycle is

    L_0, R_a, L_a, R_(a+b), L_(a+b), R_(2a+b), L_(2a), R_b, L_0.

With b=3a the left coordinates are 0,a,4a,2a, and the right coordinates a,4a,5a,3a. They are distinct within each side. All successive edges have offsets 0,a,b. This proves the remaining case and the equivalence.

## Sharp order and explicit family

The norm N is the word norm on Z^2 for steps (1,0),(0,1),(1,-1) and their negatives. Indeed when u,v have the same sign use the coordinate steps; when they have opposite signs use the diagonal step as often as possible and the remaining coordinate steps. The lower bound follows from the triangle inequality and each generator having norm one. Consequently the ball of radius four is B2-B2, where B2 is the ball of radius two. Split any norm-at-most-four shortest step sequence into two pieces of length at most two, and negate the second. B2 has 19 points (1+6+12). Absence of the short relations is therefore equivalent to injectivity on B2 of (u,v) -> ua+vb. A finite abelian A supporting such a graph must have |A|>=19; its graph has at least 38 vertices.

The bound is attained in Z/19 with a=1,b=8: for v=1,2,3,4, the interval of possible u is [-4,4-v]. The intervals for u+8v are respectively [4,11], [12,18], [20,25], [28,32], none containing a multiple of 19. For v=0 the only allowed zero relation is u=0; negative v follow by symmetry. This graph has no 4- or 8-cycle. For every n>=21 the cyclic graph with offsets 0,1,5 also works. The identity u+5v=(u+v)+4v gives |u+5v|<=20 for each pair of norm at most four. If u+5v=0 with v nonzero, then |u|=5|v|>=5, which exceeds the allowed norm. Thus every nonzero such pair has 0<|u+5v|<=20. Both cyclic constructions are connected because the offset difference 1 generates the group.

The finite test additionally checks every normalized offset triple over cyclic groups of orders 3 through 40 and 16 other direct-product presentations. At order 19 exactly 18 unordered choices {a,b} with zero included are good; multiplying by the inverse of one offset gives ratio 8 or 12 (mutual inverses mod 19). Thus the minimum-order abelian-offset graph is unique up to isomorphism. Order 20 has no such graph among the two isomorphism types of finite abelian groups of that order (the test includes both cyclic and two equivalent noncyclic presentations). These finite classifications are computational supplements, not Lean results.

## Actual local verification

- Ran python3 -I verify_abelian.py to completion, with zero exit. All 12,096 distinct offset pairs within the 54 tested group presentations agreed between the simple-cycle DFS and the arithmetic predicate. The original JSON output (not a reconstructed summary) is verify_abelian.json.gz. It includes 60 nonzero relations and the 19-point ball; source Git blob 583edec00142420b039dc44c612585925a666a6b.
- The old 38-vertex search witness from December 5 is exactly isomorphic to the cyclic 0,1,8 construction. NetworkX found the mapping; equality of the relabeled edge sets was checked explicitly. The original edge list and mapping are in old-witness-isomorphism.json.gz. One can verify independently by checking that map is a bijection and that its edge images equal all (i,19+(i+s)%19), i=0,...,18 and s=0,1,8, as unordered pairs.
- The prior complete December 5 computational packet was recovered from the conversation attachment erdos64_bipartite_sharp_extension.zip (SHA256 709fc0bb105d2209d0ebb81e2cccc7fe31272cf0a060c14c886c3e5bfd4e5f3c). Every original file passed its included SHA256SUMS, and running its original verify.py reproduced all explicit witness checks and the six archived exhaustion summaries. The complete extracted directory is preserved byte-for-byte in recovered-original.tar.xz, including both independent exhaustive implementations, previous implementations, the original counterexample generator output, all original logs, timing files, README and manifest. The archive was repacked without altering any member contents; its SHA256 is f6b0fb73f5d5b557304addd19a9fedf38d7cf2aac31689166eaf7bbfd14a5adf. Unpack and run sha256sum -c SHA256SUMS inside the extracted directory. The earlier general finite bounds remain computational results, with no kernel or upstream credit.
- One attempted fresh rerun of the original vertex-deletion bound at cubic order 36 timed out without a result; no improvement to the three-deficit bound follows. No new registered claim or Lean check was launched.

The independent verifier `verify_halfpaths.mjs` checks the same 12,096 pairs across all 54 group presentations. It constructs each adjacency list and seeks two internally disjoint simple paths to a common midpoint. It compares their cycle test with injectivity on the 19-point radius-two ball. The complete V8 execution is recorded in `halfpath-replay.json`.

## Scope and integration

This handoff is intentionally separate from W405's live official repair at f7adfe9ca424ac13f38db778299a8c3522898baf. It contains only auxiliary mathematics and its original evidence, and leaves the existing checker 47588185415, ownership registries and publisher untouched. The all-group theorem offers a short symbolic route to the sharp example and an infinite family, rather than an exhaustive proof of the general bipartite bound. Formalizing it would be a separate research task, not a proof of the registered W405 target.
