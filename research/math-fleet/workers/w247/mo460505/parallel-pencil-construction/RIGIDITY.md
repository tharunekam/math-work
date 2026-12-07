# The minimum-support order-three projection is rigid

Under the hypotheses of the [minimal parallel-pencil theorem](README.md), the intermediate 22-point binary design has trivial automorphism group. The normalizer of the physical order-three action in the full automorphism group of the 66-direction design is precisely the given cyclic group of order three. More generally, the setwise stabilizer of the partition into the 22 three-cycles is that same cyclic group.

In the 22-point design symbols from the same one of the eleven groups never occur together. Every two symbols from different groups occur together three times. Thus every automorphism preserves the eleven groups as a partition. The preceding theorem bounds its image on the groups by two.

## No projected involution

There is one conjugacy class of involutions of the biplane. In the standard numbering use the image list (0,1,5,3,7,2,8,4,6,10,9). Its three fixed supports are

- {0,2,3,5,9,10}
- {0,1,2,4,5,7}
- {1,2,3,5,6,8}

On the first support the two fixed indices 0 and 3 must have different local forms. Indeed this is the sole fixed support containing their pair. The other two supports on the pair are exchanged and cancel in the equality-parity condition. Likewise 9 and 10, which form a moved pair, must have different forms on this same support. But the induced permutation of the at most three form classes fixes the distinct classes of 0 and 3 individually, so it fixes every class. Hence 9 and 10 have the same form. This contradiction eliminates the induced involution without any choice of ternary coordinates.

## No internal binary flip

An automorphism acting trivially on the eleven groups could only flip the two binary symbols on a nonempty subset U of the groups. On any biplane support, its restriction must belong to the translation space of the four binary words. These words are the full affine plane of dimension two described in the preceding theorem. Every nonzero translation has weight at least three. If w=|U| and t_b=|U∩b|, double counting gives Σt_b=6w and Σt_b(t_b−1)=3w(w−1). Since t_b=0 or t_b≥3, it follows that w≥5.

Put F equal to the complementary set of unflipped groups. On a support meeting U all positions of F use the unique one of three linear forms annihilating its nonzero translation. Consequently, if two indices of F were on no support contained wholly in F, all three of their common supports would have agreeing forms. This contradicts the even parity condition. As |F|≤6, it follows that if |F|≥2 then F itself is a biplane support. For two indices of that support, the other two common supports meet U and have agreeing forms. Their forms on F must be different. Six positions cannot have pairwise different forms when there are at most three.

It remains to check F empty or a singleton. At each support meeting U all its U positions use one of two forms. Give these forms local binary labels t(b,i). On a six-active-position support each form must occur three times, since neither may occur more than three times. On a five-active-position support the two counts must be two and three. For any active pair i,j, the three common supports enforce Σ(t(b,i)+t(b,j))=1 modulo two. Set one bit to zero per support. Both affine systems have dimension ten. Among their 1,024 solutions the numbers with zero, six, eight and ten balanced supports are respectively 12, 660, 220 and 132, and none have eleven. The [verifier](rigidity.mjs) tests each possible inactive group and checks all original equations on each enumerated solution.

## Recovering the normalizer

Now let an automorphism of the 66-direction design preserve the partition into the 22 three-cycles. Since the 22-point projection is rigid, it acts within each of these cycles. Choose additive ternary coordinates in which the prescribed order-three action adds one. Every permutation of a three-element cycle acts in the form x↦aᵢx+uᵢ, with aᵢ equal to 1 or −1. On each binary support the three physical blocks are given by coordinates t(b,i)+v for one parameter v common to all six positions. Preserving these three blocks makes all six slopes aᵢ equal, by comparing the images for two different v. The support-point incidence graph is connected, so all slopes are equal everywhere.

For common slope one, preservation forces uᵢ to be constant across each support, hence constant globally. This gives exactly the three original simultaneous translations. For common slope minus one, preservation would give 2t(b,i)=uᵢ−d_b throughout the incidence graph, for constants d_b on the supports. The coordinate differences between two binary points on their three common supports would then all be equal. The direction design requires these three differences to be distinct. Thus this case is impossible. Any automorphism normalizing the original order-three group preserves its orbit partition, giving the asserted identity of the normalizer with the group itself.

This theorem constrains the smallest possible group projection of a physical order-three geometry. The existence of an asymmetric 22-point projection with a genuine ternary lift remains open here. The [machine-readable check](rigidity-receipt.json) lists the fixed supports of the involution and the two parity enumerations.
