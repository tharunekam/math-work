# The normalizer of an eleven-subgroup is cyclic of order 11 or 22

Let G be the automorphism group of an arbitrary Steiner 2-(66,6,1) design, and let P≤G have order eleven. Then its normalizer N_G(P) is either **C11 or C22**. In particular P is central in its normalizer and Burnside's normal p-complement theorem gives G a normal subgroup of index eleven.

The order-55 proof in README.md and the previously established C33 obstruction show that only 2 and 11 can divide the normalizer. Every nonidentity order-eleven element acts without fixed points (see README.md), so an eleven-group acts freely on 66 points and its order divides 66. It remains to constrain involutions in the normalizer.

## No inverting involution

Suppose h conjugates a generator of P to its inverse. On any one of the six P-orbits that it fixes setwise, h acts as a reflection x↦a−x and fixes exactly one point. Write f for its number of fixed layers: f=0,2,4 or 6. It has f fixed points on the full point set. Every h-invariant C11 orbit of blocks likewise has exactly one h-fixed block, and all other orbits of blocks are interchanged in pairs. Write s for the number of fixed blocks, equivalently the number of invariant C11 block orbits. Thus s≤13.

For a fixed block let j denote its number of fixed points. Then j is even. Counting moved points across fixed blocks counts each moved point once: the unique block through x and h(x) is precisely its fixed block. Consequently 6s−Σj=66−f. Each pair of fixed points lies in a unique fixed block as well.

For f=0 this gives s=11. For f=2 there is a single fixed block with two fixed points, the others having zero, again s=11. For f=4 either the four fixed points are collinear or their six pairs are covered in six blocks with two fixed points apiece. The second case would give 6s=62+12, impossible. In the first case s=11.

If two layers X,Y are interchanged, use coordinates in which h carries x in X to −x in Y. A fixed block containing two distinct points x,y in X would contain −x,−y in Y. The ordered pairs from x to −y and from y to −x repeat the same cross-layer difference. Its C11 orbit would cover a point pair twice. Therefore each fixed representative, and each of its translates, contributes **no within-X difference**. The eleven invariant block orbits and the two remaining paired orbits exhaust all thirteen. If the two other representatives meet X in a and b points, the five within-X difference classes force

    binomial(a,2) + binomial(b,2) = 5.

An individual C11 base block meets one layer in at most three points, so each term belongs to {0,1,3}. No sum equals five. This rules out f=0,2,4.

For f=6, after coordinate shifts h acts as x↦−x on all layers. Every noninvariant block orbit is transversal: a repeated layer would give an unordered difference duplicated by the other member of its swapped pair. An invariant representative uses in any layer the empty set, its centre alone, or a symmetric pair. A centre together with a symmetric pair would repeat an internal difference. Two symmetric pairs in one layer would do the same.

Each layer therefore receives five symmetric pairs, one for each of its five unordered differences. In total it receives thirteen incidences from the thirteen base blocks. There are 13−s single incidences from the noninvariant transversal representatives and ten points from its five symmetric pairs, so this layer occurs as a singleton in s−10 invariant representatives. Hence s≥10, and s is odd, leaving 11 and 13. At s=13 there are eighteen incidences of the six centres with fixed representatives, and their fifteen pairs occur once. If n_j counts fixed representatives containing j centres, then
Σ(j/2)n_j=9 and Σ binomial(j,2)n_j=15. Their difference is 6=4n₄+12n₆, impossible.

At s=11 each centre lies on exactly one h-fixed block. All six consequently lie together, since every two determine a fixed block. This gives the all-zero transversal. The other two noninvariant transversal block orbits are negatives of one another. Normalize their chosen coordinate in one distinguished layer S to zero; their remaining coordinates then have the form a and −a. On this S-layer the other ten C11 representatives comprise five double blocks and five disjoint ones. These data are precisely the proportional-transversal cases checked in the sibling [eleven-transversal-frames](../eleven-transversal-frames/README.md) packet. All 52 proportional frames, including this ratio, have zero full completions. Thus f=6 is impossible as well.

## The two possible normalizers

Every normalizing involution must now centralize P. If it fixes a P-orbit setwise it fixes all its eleven points: a permutation commuting with an eleven-cycle must be one of its powers, and an involution on that orbit must be trivial. A nontrivial involution on six objects with a fixed orbit has at least two fixed orbits, which here would give at least 22 fixed points. Yet a moved point of the design lies on at most one fixed block (it must contain its image); that block has at most four fixed points and the other twelve blocks through the point have at most one apiece. Thus there are at most sixteen fixed points. The involution must interchange the six layers in three pairs, an odd permutation.

The sign of the action on the six layers is consequently negative on every involution of the normalizer. If a Sylow 2-subgroup of the normalizer had order at least four, the kernel of its sign action would have even order, hence would contain an involution of positive sign. Therefore the normalizer has at most one factor of two. Its order is 11 or 22, and any involution in it centralizes P. This proves the assertion.

The remaining cyclic order-22 option does not assert existence. It would act regularly on three 22-point orbits. This statement concerns bare direction designs and does not assert an order-eleven geometry on 133 points.
