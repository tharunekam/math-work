# Smallest Euclidean sets containing every model

The 322 explicit triangular thirteen-point models admit copies in a common 20-point planar set. Their 69 models with three rare distances admit copies in a common 17-point set. Both bounds are sharp even if each copy may be translated, rotated, reflected and rescaled by its own nonzero factor.

The coordinates of both positive examples and the labelled placements of every model are in `triangle-universal-carriers.json`. All positive placements use unit scale. Coordinates (x,y) stand for x+yω, where ω is the unit complex number with positive imaginary part and ω²=ω−1.

## Three models force twenty points

Normalize one copy of model 184 to its printed coordinates. Any thirteen-point model occurring with it in a carrier of at most nineteen points must share at least seven points with that fixed copy. Two distinct matched sites determine an orientation-preserving similarity, or alternatively a similarity reversing orientation. For source a,b and target x,y the preserving map is x+(y−x)(z−a)/(b−a). Conjugating all source coordinates first gives every reversing possibility. Thus enumerating 78 source pairs, 156 ordered target pairs and both orientations covers all relevant maps. The coordinates lie in Q(ω); division uses ω̄=1−ω. The independent verifier stores numerator pairs and a positive denominator reduced by their common integer gcd.

For model 124 this gives 12 different placements with at least seven common points, from 14,460 distinct transformations determined by at least two possible matches. Squared scale is 1 in eight cases, 4/3 in two, and 1/3 in two. For model 116 it gives 60 placements from 14,352 transformations, all with unit scale. The 720 possible unions of one surviving placement of each with model 184 all have at least 20 sites. Every pair of the 322 shapes can fit in nineteen: all shapes other than 184 occur in the stored 18-point carrier, and each of the other 321 overlaps 184 in at least seven sites in one recorded lattice placement. Hence three is the smallest number of these models that can force twenty points.

There are exactly 70 triples with this property among all 5,512,640 triples of the 322 models. Every obstructing triple contains 184. For the 51,360 remaining model pairs, the verifier first seeks a pair of ordinary lattice placements giving at most nineteen sites together with 184. It rechecks each failure with the unrestricted exact similarity search. All 70 survive that independent check. The other triples occur in the positive carriers above.

## Two extremal models force seventeen points

For models 0 and 215 the maximum number of shared points under any similarity is exactly nine. The complete ordered-pair enumeration visits 12,864 distinct maps for this pair. Their union must therefore contain at least seventeen sites. Exactly two of the 2,346 pairs of distinct extremal shapes force seventeen: (0,215) and (152,215). For the latter the second computation visits 14,256 maps and again gives a maximum overlap of nine. Every other pair has an ordinary unit-lattice placement with at least ten common sites.

Run `node verify-global-carrier-minima.mjs` for the complete exact finite replay. A second calculation using translation histograms and a common coordinate denominator 13,104 independently recovered the 0,116,22 obstruction with 184. These finite results concern the stated family of 322 explicit configurations. They supply no assertion that all real thirteen-point configurations belong to the family.
