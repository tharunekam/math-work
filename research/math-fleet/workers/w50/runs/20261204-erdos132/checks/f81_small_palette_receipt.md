# F81 fixed-edge small-palette theorem (2026-12-08)

Independent W50 evidence, extending the F27 census and the conditional odd-residue table transfer. This does not touch the live foreground claim or constitute a canonical proof.

Over F81, in either nondegenerate binary quadratic form, a set with all pair norms nonzero and exactly 2, 3 or 4 labels has at most 10 sites. With exactly 5 labels, every set has at most 11 sites; all 11-site sets have at least three realized labels with at most 11 unordered edges. The only two five-palette symmetry representatives permitting 11 sites are split. In rank one, every label is rare by the two-neighbor bound. One label is impossible for four sites in characteristic three by OddResidueTable.four_equal_impossible. Combined with the previously accepted 5–10 site theorem, this yields the physical two-rare conclusion for at most five doubling orbits at an F81 place where all normalized squared distances are units, conditional on the existing transfer and finite certification. Existence of such a place for an arbitrary real configuration is not established.

## Proof and coverage

Use F3[t]/(t^4+t+2), i.e. t^4=1-t. All 80 nonzero elements have inverses by the computed multiplication table; the first nonsquare in coefficient encoding is t, encoded 3. The forms are xy and x²-t y². All nondegenerate binary forms are equivalent up to scaling to these. Multiplication by nonzero norm in the quadratic extension gives all scalar similarities and norm-one isometries in the anisotropic model, and the analogous split operations are (x,y)↦(sx,y) and (x,y)↦(sx,s⁻¹y). Frobenius preserves xy. For the anisotropic model, applying the f-th Frobenius and multiplying the y coordinate by t^((3^f−1)/2) transforms the norm by Frobenius, since t times the square of that factor is t^(3^f). Thus palette scaling and Frobenius preserve both problems.

Normalize a palette to contain 1. For each k-subset P containing 1, take the lexicographically smallest bit-mask of all P^(3^f)/d^(3^f), f=0..3 and d∈P. The candidates are precisely the normalized members of the full scale/Frobenius orbit. If the normalized orbit has m members, its full orbit has 80m/k members by counting pairs (palette, chosen label) and normalizing. The implementation verifies that the sum of m is C(79,k−1) and that the sum of the full orbit sizes is C(80,k). Distinct minima correspond to disjoint orbits.

Every exact-k configuration realizes norm 1. Translate its first endpoint to zero and use a norm-one isometry to send the other to (1,1) in the split form or (1,0) in the anisotropic form. Every other vertex lies in a fixed-edge cell determined by its two endpoint norms a,b∈P. The split equations xy=a and (x−1)(y−1)=b give x+y=a+1−b, hence at most two ordered solutions. The anisotropic equations x²−t y²=a and (x−1)²−t y²=b fix x and determine y², hence at most two. Consequently at most 2k² candidates exist, regardless of field size. The exhaustive bitset search tests existence of nine mutually compatible other vertices (11 total sites). Greedy proper coloring and cardinality bounds are safe pruning; the independent version changes the fixed edge to its negative and removes coloring pruning entirely. Both agree on all four- and five-palette outcomes. The second search shares field arithmetic and orbit generation, so is not a fully independent implementation of the entire enumeration.

The two exceptional palettes are (1,2,42,43,44) and (1,2,42,44,76). Independently implemented Horner field arithmetic and NetworkX maximal-clique enumeration found 12 and 16 maximal fixed-edge cliques of size ≥11 respectively, all exactly 11. Counts for the first are (10,10,11,12,12) or (10,10,15,10,10), and for the second (16,4,16,9,10). In every case at least three labels have ≤11 edges; all five labels occur. Every possible ≥11-site configuration extends to a maximal clique, so the two exceptional cases are closed without dependence on the pending physical 11-site theorem.

## Exact receipts

Compile both cpp files with g++ -O3 -std=c++17. Run the main binary for k=2,3,4,5 and the independent binary for k=4,5. Run python f81_exception_replay.py with NetworkX.

Main source SHA256 399715c27dd87886f1842fe549327563f41772f6f5c0f82fd949f0d3a198777b; Git blob 5008719c31501da43cf8a7f0557571ebb01f26db.
Independent source SHA256 ff263460e085e3119073e575980b13db85172898e2c29154318289f6c317f88b; Git blob a28fcaea5d876a9b6a97dc63a656f3a809a9e8a1.
Python source SHA256 1225a9c69afa99b5563d51adddafd95914199419081e8068ef13a205eac16beb; Git blob 6e8416b7f05684ac1c450ab605755d233566e175.

Main exact stdout:
```
COMPLETE k 2 nonsquare 3 representatives 13 normalized 79 full 3160
form 0 nodes 0 capacity 7 large 0
form 1 nodes 0 capacity 7 large 0
COMPLETE k 3 nonsquare 3 representatives 269 normalized 3081 full 82160
form 0 nodes 134 capacity 17 large 0
form 1 nodes 187 capacity 17 large 0
COMPLETE k 4 nonsquare 3 representatives 5005 normalized 79079 full 1581580
form 0 nodes 4625 capacity 31 large 0
form 1 nodes 4813 capacity 31 large 0
LARGE 0 palette 1 2 42 43 44
LARGE 0 palette 1 2 42 44 76
COMPLETE k 5 nonsquare 3 representatives 75358 normalized 1502501 full 24040016
form 0 nodes 75859 capacity 47 large 2
form 1 nodes 75812 capacity 47 large 0
```
SHA256 of individual stdout: k2 f40874fd846afe16055091ce43f72e1e03738fc60972d6b050ad34b10bb8b4a7; k3 f3355191198d2f47a1e0854f87c34c77d6eb1ba93734f6f1e4772c635e2c6459; k4 612d27cc131c1473c021db92197a6b21b4fa1f94491f37800d1c850d78ec2394; k5 d1c4a9c308c0f9b2dc9b620bebd54b125820bfd8d71d6ec6e8cb51ba2bdf008d.
Independent k4: nodes 41056/51106, zero large; SHA256 def81ba5752d0da3063a757893bbbaaca5dbb1bb735f88520dcdd1149c47372d. Independent k5: nodes 1302204/1474063; same two split exceptions, no anisotropic; SHA256 e63d8539b7c2f64afcd66a9596315533a41fbf4bdc4e96e63cdeb4d12591c1cd.
Python final lines:
```
COMPLETE (1, 2, 42, 43, 44) common 47 large 12 max 11 minimum_safe 3
COMPLETE (1, 2, 42, 44, 76) common 47 large 16 max 11 minimum_safe 3
```
The raw Python stdout digest f487c2ae4ee9354ec142ff9e3d741cb4e14c8bafc060a09055d24920beea3c15 is informational; maximal clique order may vary with library version.

## Status
This is an ordinary mathematical and exact computational result, not a Lean proof of the complete finite census. The general two-anchor cell lemma is a separate stock candidate. The previous F27 and valuation gates remain queued. No root submission or claim.
