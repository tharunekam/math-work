# Hall-deficient exterior profiles and forced-blue circuits

Independent W16 support, not a solution of Erdős 77. This extends BoundaryExteriorInteger.md (43741a23d9bc8ef16d5fb6ef7392928b40a29f42) by detecting incompatible edge constraints even when all local intersecting-family capacity inequalities hold.

## Exact graph criterion

Let S be a red clique of size r-1 in a complete red/blue coloring, U its exterior, and B_v the set of blue neighbors in S of v in U. For any red clique T in U, put J(T)=union_{v in T} B_v. Then T union (S minus J(T)) is red complete. Consequently absence of red K_r implies |T| <= |J(T)|. Conversely this inequality for every red clique T in U excludes every red K_r: its portion in S must avoid J(T). This also implies all B_v are nonempty. Applying the inequality to every subclique gives Hall's condition: each red clique is independent in the transversal matroid presented by the supports B_v. A minimal deficient set C (|C|>|J(C)| with no deficient proper subset) has |J(C)|=|C|-1 and each element of J(C) occurs in at least two of its supports, by deleting individual vertices. Every deficient set contains a minimal one. Therefore red K_r avoidance is equivalent to requiring at least one blue edge inside each minimal deficient set. The same edge-hitting requirement holds for all deficient sets, whether minimal or not.

For s=3, blue triangle avoidance prohibits a blue exterior edge between two vertices with intersecting blue supports. Thus if a deficient set has exactly one pair of disjoint supports, the corresponding edge must be blue. The set of all such forced edges must itself be triangle-free. In contrast, the local intersecting-family capacity only rejects deficient sets with zero disjoint pairs. For general s>=3, an exterior blue (s-1)-clique is prohibited if its supports have a common pin, and exterior blue s-cliques are prohibited regardless. Together with the red-clique criterion these are necessary and sufficient constraints on the exterior coloring: a blue clique can use at most one anchor vertex. This is an exact finite reduction, not a proof of a useful asymptotic rate in the diagonal case.

## Strict obstruction beyond every local intersecting-family cap

Take r=6,s=3, |S|=5 and 13 exterior vertices indexed 0,...,12. Their blue-support bitmasks in decimal, in index order, are

    1,2,3,4,7,8,9,12,18,20,21,24,26.

Every anchor has exactly five blue neighbors. For every nonempty P subset S the count of vertices with B_v disjoint from P is at most R(6-|P|,3)-1-(5-|P|), using the smaller Ramsey numbers R(1,3)=1, R(2,3)=3, R(3,3)=6, R(4,3)=9, R(5,3)=14 (references as in BoundaryExteriorInteger.md). For every b in S and P subset S minus {b}, the count of vertices with b in B_v and B_v disjoint from P is at most 5-|P|: these vertices must be red complete, and can be joined to P. There are 31 pure and 80 mixed constraints; all pass.

More strongly, every pairwise intersecting subfamily of these 13 supports satisfies |T|<=|J(T)|. This implies the bound |T|<=|K| for every intersecting subfamily supported in any K subset S. The exhaustive integer verifier independently checks all 8191 nonempty subsets, finding 183 pairwise intersecting subfamilies and no violation.

Nevertheless no exterior edge coloring can realize these profiles in a red-K6/blue-K3 avoider. Three witnesses suffice:

| Deficient vertex set T | Its support masks | Union mask | Only disjoint pair |
|---|---|---:|---|
| 0,5,6 | 1,8,9 | 9 (2 pins) | 0,5 |
| 0,2,4,8,10 | 1,3,7,18,21 | 23 (4 pins) | 0,8 |
| 5,8,11,12 | 8,18,24,26 | 26 (3 pins) | 5,8 |

Each T is larger than its union and therefore cannot be red complete. Every pair except the indicated disjoint pair is forced red by a common blue anchor neighbor. Hence all three indicated edges must be blue, forming the forbidden blue triangle on 0,5,8. This is a short contradiction independent of any search software.

The complete replay also finds 6120 deficient sets, 600 inclusion-minimal deficient sets, 31 deficient sets with exactly one disjoint pair, 19 distinct forced edges, and two forced blue triangles. Minimality is tested by dynamic programming over all proper subsets, not merely testing whether one deletion removes deficiency.

## Reproduction and limits

The profile was discovered with a native SciPy MILP search over binary-support multiplicities and intersecting-family capacity inequalities; the discovery method is not needed to verify the result. Run `node check_profile_circuits.js` to regenerate profile-circuit-replay.json with only finite exact integer tests. The verifier does not presume that any coloring of the exterior exists.

This is a genuine graph-specific constraint rather than a bound relying on the stronger arbitrary-pin premise. It strictly improves the earlier single intersecting-family obstruction in this small asymmetric example. The unique-disjoint-pair forcing argument specifically uses s=3, so it does not establish separated-scale diagonal control or either parent goal. The general Hall criterion holds for the diagonal case but further reasoning is needed to turn its hitting constraints into asymptotic estimates. No Lean kernel acceptance is claimed for this second written result. No upstream filing is warranted.
