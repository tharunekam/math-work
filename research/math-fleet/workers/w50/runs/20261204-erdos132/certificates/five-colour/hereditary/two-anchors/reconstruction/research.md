# From the 57 nine-site charts to the 19 ten-site charts

A ten-site configuration with every nine-point deletion in the model catalogue admits a four-site anchor of normalized edge type 012323 or 012324. The two types share their first four distinct labels. This fixes a permutation of the five distance names, including the fifth label if a particular chart uses only four.

For a fixed anchor, encode each other site by the four ordered labels of its edges to the anchor, as an integer in base five. Two sites with identical codes, together with the anchor, use only six vertices. Some nine-site deletion therefore contains all six. The all-chart nine-site separation theorem rules out that equality. Thus the six outside sites have a strict order. The same order restricts to a strict order on every five-site outside deletion.

The registered model of each deletion supplies concrete site and colour maps for its five-point card. Since monotone enumerations of the same finite set coincide in every slot, the card computed in that model describes the physical sites in their ambient order. This argument is represented by `describes_sorted`.

Delete the greatest outside site to form card A, and delete the next greatest to form B. Their four-point prefix and six internal prefix edges agree. They determine all six outside signatures and fourteen of the fifteen edges between outside points. The remaining hue is the distance between the last two sites. The six checked parent-card memberships and that hue drive the existing finite extension test. The reconstructed ten-site card agrees with every measured edge. The steps are `AnchorFields.six_from_five` and `FiveColourAnchor.reconstruct`.

The two stored shapes have 569 and 464 distinct nine-site cards, and 262 and 188 ten-site cards. The independent reconstruction enumerated all 1,596 and 1,096 ordered anchor occurrences, respectively. The 1,483 chosen witness permutations satisfy all 57,438 off-diagonal edge equations. The 450 ten-site cases account for 20,250 of those equations. The command for a fresh data replay and stock verification belongs in the certificate directory with the immutable source bank.

## Verification boundary

Lean 4.33.1 already verified `NineSeeds.exists_seed`, the generic shape and signature transport, the generic common-neighbour separation criterion and the first complete nine-site separation case. The all-57 numerical separation run is 47794629200. The generic reconstruction sources in this directory require their own kernel receipt. The full physical classification also requires the finite atlas statement for every admissible anchor of every nine-site model, the inverse site/hue witnesses for each ten-site card, the codec laws for the finite join, and physical coverage of all nine-site deletions. The 57- and 19-entry catalogue sizes alone prove none of these universal premises.

## Eleven and twelve sites

The same induced-card recurrence works at every larger size for which the nine-point model coverage is available. A four-point frame and two exterior points still fit in a nine-point subconfiguration. Thus exterior signatures are globally distinct. At each size choose the greatest and second-greatest exterior signatures, join the two cards omitting them, and test all remaining deletions. `AnchorFields.hereditary_step` gives the general mathematical implication, and `extend_sorted_decks.mjs` enumerates the candidates from the immutable labelled models. Its histogram counts are invariant under both vertex and hue permutations.
