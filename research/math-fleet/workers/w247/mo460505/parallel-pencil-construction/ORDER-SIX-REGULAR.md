# A parallel class with regular order-six labels requires at least seventeen supports

Let D be a Steiner 2-(66,6,1) design with a parallel class of eleven six-point groups. Suppose one group G of order six acts regularly on the six points of every group, preserving each group setwise. Both possible groups G, cyclic or symmetric, are covered. The 132 transversal blocks fall into 22 free G-orbits. Their projections to the eleven groups must include **at least seventeen distinct six-subsets**. At most five of the projected six-subsets can occur twice.

## Two cosets and singleton supports

The order-three subgroup K of G is normal and divides each group into two three-point orbits. A G-orbit of transversal blocks gives two complementary binary words on its six group indices. A word specifies the K-orbit used in each group. Two words from different orbits of blocks of K can agree on at most three group indices. Otherwise one physical block of the first orbit meets one of the three blocks of the second orbit at least twice. If two different G-orbits project to the same six-subset, a word from the first orbit has Hamming distance at least three from both complementary words of the second. Its distance from each is therefore three. Three different G-orbits on the same six-subset would produce three binary words at pairwise odd distances, an impossibility. All support multiplicities are one or two.

Let s be the number of supports of multiplicity one and d the number of multiplicity two. Then s+2d=22. Each of the eleven group indices occurs twelve times and each pair occurs six times, counting multiplicities. These counts follow by dividing physical incidences by the common orbit size six. Put one coordinate on each singleton support. For each group index take its binary vector marking the singleton supports that contain it. Each vector has even weight and any two have even scalar product. Their span C is therefore self-orthogonal. The original singleton supports are distinct, so their coordinate functionals on C are distinct.

For s>0, extend C to a binary self-dual code on these s coordinates. One may first adjoin the all-one vector, since C has only even weights, and then take a maximal totally isotropic space in the alternating quotient of its orthogonal space. A word of weight two in the extension would identify its two coordinates on C, so none exists. In systematic form [I|A], the m=s/2 rows of A are distinct odd-weight vectors of length m, each of weight at least three, and distinct rows are orthogonal. This is impossible for m=1,2,3. For m=5 no row can be all ones because a different odd row would have nonzero scalar product with it. Hence the five rows all have weight three. The complements of their supports would be five distinct edges of a five-set, pairwise meeting in one vertex. A pairwise-intersecting family of edges is contained in a star or a triangle and has size at most four. This excludes s=2,4,6,10.

## The eight-singleton case

With s=8 every nonzero column word for a group index has weight four or eight. The self-dual extension has no words of weights two or six, the latter by complementation. Across all eleven group indices there are 8·6=48 singleton incidences. At least one index must therefore occur eight times. Two such indices would occur together eight times, exceeding six. There is exactly one such index x, and the other ten all occur four times.

Of the seven doubled supports, two contain x by its replication number twelve. They consist of x and two complementary five-sets of the other indices: every pair involving x occurs already four times in singleton supports and requires one doubled support. Fix one such five-set A. Each member i of A also belongs to three of the five doubled supports avoiding x, by its replication number. Let eᵢ be the complementary two-subset of their five labels.

Group the points of A according to their four singleton coordinates, up to complementation. Two points in A cannot have equal singleton words. Their four joint singleton incidences and their common doubled support through x leave no remaining joint occurrence, while two three-subsets of a five-set intersect. Each class therefore has at most two members. Distinct classes have two common singleton coordinates, by even intersection, equal weight four and exclusion of equality or complementation. Their required common occurrences consequently give exactly two doubled supports, one through x and one avoiding x. Their three-subsets on the five doubled supports avoiding x intersect in one point. Equivalently their pairs eᵢ are disjoint. Five points of A require at least three classes. Representatives of those classes would give three disjoint edges of a five-set. This excludes s=8.

## The doubled biplane

If s=0 the eleven distinct six-subsets give a symmetric 2-(11,6,3) design. Complementing gives the unique 2-(11,5,2) biplane, whose blocks are the translates of the quadratic residues modulo eleven. See the [published classification at k=5](https://www.sciencedirect.com/science/article/pii/S0097316504001207/pdf).

On each six-subset b write a bit t(b,i) for the difference between the chosen binary words from its two G-orbits at group index i. Exactly three of these six bits are one by the distance argument. For fixed i,j the three supports containing them each contribute four binary words. Across those three supports every one of the four ordered pairs of binary labels must occur three times, by the K-orbit lengths and the original index one. In a support with t(b,i)≠t(b,j), each binary label pair occurs once. When the bits agree, two label pairs occur twice each and the other two are absent. Reducing the desired multiplicity three modulo two gives

$
\sum_{b\supset\{i,j\}}\left(t(b,i)+t(b,j)\right)\equiv 1\pmod 2.
$

Complementing all six bits of a support fixes its equations and the desired weight three. Set one bit per support to zero. The resulting affine system on 66 binary variables has dimension ten. Enumerating all 1,024 solutions, 12 have no balanced supports, 660 have six, 220 have eight and 132 have ten. None has eleven. The [checker](doubled-biplane.mjs) verifies every original parity equation on every reported solution.

Thus s is at least twelve. At least (22+s)/2 ≥ 17 different supports are necessary. The order-six group in this theorem is an additional symmetry of the direction design. In the physical order-three problem only the semiregular order-three group is required.

The ordinary connection between such a regular group action and a generalized Bhaskar Rao design is described in [Theorem 13 here](https://doi.org/10.1016/j.disc.2008.12.003).
