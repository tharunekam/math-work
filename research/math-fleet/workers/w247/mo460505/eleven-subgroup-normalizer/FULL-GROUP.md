# Order eleven determines the full automorphism group of a 66-point design

**Theorem.** If a Steiner 2-(66,6,1) design admits an automorphism of order eleven, its full automorphism group is cyclic of order eleven.

This is a statement about every bare direction design, whether or not it extends to a Steiner triple system on 133 points. W102 obtained the corresponding conclusion for full (133,3,13) geometries by using their intrinsic 13-point planes in [GROUPS.md](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/GROUPS.md). The present result allows arbitrary Steiner 2-(66,6,1) designs and uses no plane-extension hypothesis. In particular any new eleven-symmetric direction design sought by the C11 transversal search must have exactly eleven automorphisms.

## Elimination of the last cyclic order-22 case

The argument in [CYCLIC-NORMALIZER.md](CYCLIC-NORMALIZER.md) shows that the normalizer of a subgroup P of order eleven is either P itself or cyclic of order 22. The latter acts regularly on each of three 22-point layers: its involution interchanges the six P-orbits in three pairs. Label each larger layer by the integers modulo 22.

The involution acts as translation by eleven. Through the two points of each opposite pair there is one invariant block. An invariant block contains three such pairs, so there are exactly eleven invariant blocks. No six-block can be stable under the eleven-subgroup. Consequently there is a single block orbit of length eleven and six full block orbits. The short orbit must contain exactly one opposite pair of each layer: two opposite pairs of the same layer would cover its opposite pairs twice under development. Independent choices of layer origins put its base block at {0,11} in every layer.

Write a_i for a layer’s multiplicity in long representative i, with six indices. Each point has one short block and twelve long incidences. Its layer has ten remaining unordered difference classes, the distances from 1 through 10. Thus

    Σ a_i = 12,       Σ binomial(a_i,2) = 10.

For different layers the twenty remaining directed differences give Σa_i b_i=20. Each column of the three-by-six multiplicity matrix sums to six. A single layer's sorted six entries must be 012333, 022224 or 111234. The first checker permutes these integer rows and computes the third from the column sum. Permuting the three layers and the six representatives gives exactly five possible matrices.

For each layer define v_i as the number of even positions minus the number of odd positions in the indicated subset of Z/22. Five of the ten remaining internal distances are even and five odd, so Σv_i²=Σa_i=12. Among the twenty directed differences of two distinct layers, exactly ten are even and ten odd: the two differences covered by the short orbit were 0 and 11. Hence their signed vectors are orthogonal. The possible entries satisfy |v_i|≤a_i and v_i≡a_i mod 2. Enumerating these small vectors leaves a single multiplicity matrix; the five numbers of signed triples in the checker's canonical matrix order are 0, 0, 0, 2,496 and 0.

The remaining six row types, written in layer order, are

    (0,2,4), (2,2,2), (2,2,2), (2,2,2), (2,4,0), (4,0,2).

## Pairwise compatibility already gives a contradiction

Every layer has one four-set Q, three labelled pairs in the common (2,2,2) blocks, and a fourth special pair. The six distances within Q must be distinct and none can be eleven. The four pair distances are the complement of those six distances in {1,…,10}. Up to translation of Q there are eighty admissible four-sets. Assigning the four remaining distances to the four pair slots gives 80·24=1,920 profiles for one layer. Individual block translations will be treated freely in testing two layers; the necessary conditions below therefore hold in every proposed design.

Orient an edge X→Y between profiles if two layers can cover all their directed differences: pair Q in X with the special pair of Y, and pair each of their three ordinary pairs in the corresponding slot. For subsets A,B in the corresponding blocks, take the mask B−A in Z/22. If its size is smaller than |A|·|B| the block already repeats a directed difference. Otherwise an arbitrary relative translation rotates the mask. The four masks must have disjoint translates covering Z/22 except 0 and 11. They have sizes eight, four, four and four.

The necessary edges for three layers follow a directed cycle, as the unique four-set in each layer is paired with the special pair of the next layer in the displayed matrix. The profile graph has **5,640 directed edges and no closed walk of length three**. This contradicts the required cycle, allowing repeated profiles as well as distinct ones. No cyclic order-22 design exists.

Run `node cyclic22.mjs` for the self-contained exhaustive check. It constructs four-sets directly from all four-subsets of Z/22 and canonicalizes them under translations, then tests all **3,686,400 ordered profile pairs**, with 94,440 distinct mask-cover problems after caching. Its tiling recursion takes the least missing difference and tries each remaining translated mask that contains it. A separate symmetry-based implementation tests 32 initial profiles against all 1,920 targets, then expands 94 normalized arcs by the unit and common-row permutation groups; it gives the same 5,640 edges and zero directed triangles. Run `node cyclic22-orbits.mjs` for this independent cross-check.

## From the normalizer to the full group

Now N_G(P)=P. Here the transfer proof of Burnside's normal p-complement theorem has a short direct form. Choose representatives r_C for the left cosets C of P, choosing r_P=1. For g∈G form the product over cosets C of r_{gC}⁻¹ g r_C. Every factor belongs to the abelian group P. Reindexing the factors shows that the product defines a homomorphism V:G→P. For a generator u of P, split the cosets into u-orbits. An orbit of length eleven contributes a conjugate of u¹¹=1 by telescoping. A fixed coset rP requires u∈rPr⁻¹, which for groups of prime order forces r∈N_G(P)=P. Thus the only fixed coset is P, contributing u. Consequently V restricts to the identity on P. Its kernel K is normal of index eleven and has order prime to eleven. Suppose K is nontrivial. Choose a prime q dividing its order. Its number of Sylow q-subgroups divides |K|, so is prime to eleven. The action of P on those subgroups fixes at least one, say Q. No nonidentity member of Q can commute with P, since the centralizer is contained in N_G(P)=P. Thus the conjugation action of P on the nonidentity elements of Q is free, and |Q|≡1 mod 11, in particular |Q|≥12.

The point orbits of Q have q-power sizes not divisible by eleven. P permutes these Q-orbits, and cannot fix one setwise: its own point action is free, so a P-invariant set has size divisible by eleven. There are therefore batches of eleven Q-orbits of equal size. If there were just one batch its common orbit size would have to be 66/11=6, which is not a prime power. Thus Q has at least 22 point orbits.

Every nonidentity automorphism of this Steiner design fixes at most sixteen points. Through a moved point at most one block can be invariant, because it would contain the image as well. That block has at most four fixed points, and each of the twelve others contains at most one fixed point. If none is invariant all thirteen contain at most one. Averaging the fixed-point counts over Q, the number of Q-orbits is at most

    16 + (66−16)/|Q| ≤ 16 + 50/12 < 22.

This contradiction forces K to be trivial and G=P. No assumption of solvability or classification of simple groups is used.

This theorem determines the group of any potential eleven-symmetric direction design. Existence of such a design, and of a full 133-point geometry, is a separate question.
