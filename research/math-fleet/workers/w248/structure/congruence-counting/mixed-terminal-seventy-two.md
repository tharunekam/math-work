# Mixed signed terminal descent at population 72

For all n≥4, a signed terminal sphere of size at most 72 with a missing opposite has at least as many signed vertices in the preceding sphere. The new population to check is 72, since the terminal is even at n≥1341 and the original ranks at smaller levels are already archived. Write s=2 or 4 for the number of split sites, j for the paired count in each reflected cusp, and N for a projective closed right neighborhood.

The length-50 principal certificate gives at least 75 projective right neighbors for a folded center cycle. Opposite split groups have right distance at least 47 by opposite-terminal-splits-through-46.md. Consequently a two-step center chain connecting opposite clusters gives at least 2(4+ceil(3·47/2))−6=144 signed locations. A folded pure component gives at least 150 signed locations, as do two folded reflected cusp components together. In the remaining case the cusps are separate and the component charts lift faithfully.

A split site and the left rotation of any split site have projective right distance at least **30**. To test a word through length 29, enumerate the integral bottom rows up to sign: 1,664,080 rows, coordinate height 5116. Allow every lower-left entry c=nz±1, every bounded diagonal entry a≡±d or ±d±1, and ad≡1 mod c. The case c=1 is disposed of by the integral normal form lower bound |a|+|d|−1, as before. There are 29,340 raw surviving arithmetic tuples and 5,359 distinct candidate (n,k) at 912 moduli. Each candidate admits a strictly shorter word for T^k. The verifier multiplies each word and checks its cost. None can be the short signed lift of a terminal split.

The height-three calculation and the odd-center parity improvement from the mixed-68 proof give the following complete partition counts.

| Splits | Partitions | Below 144 initially | Still below 144 after the parity bound | Residuals after isolated and fixed-component additions |
|---:|---:|---:|---:|---:|
| 2 | 44,624 | 66 | 50 | 6 |
| 4 | 36,532 | 70 | 49 | 8 |

For two splits every residual has one individually fixed pure component. The (j,pure size) pairs are (5,25), (8,19), (9,17), (13,9), (16,3) and (17,1), each with deficit six before left moves. Rotate the two splits and a paired site within distance two of each. A hit in a cusp neighborhood would require a center at least 30−2−1=27 from its nearest split; the reflected chain costs alone exceed 144. A hit in the fixed pure neighborhood would give two of its centers at distance at least 47−4−2=41. That pure component needs at least 2(4+ceil(3·41/2))=132 signed right positions. The two disjoint paired cusp stars give another 16. Eight distinct signed left images can therefore be added in every residual. The same calculations justify the earlier fixed-component additions for both s values.

For four splits the residuals (j,pure sizes,deficit) are

| j | Pure sizes | Deficit before external moves |
|---:|---|---:|
| 0 | 17+17 | 4 |
| 0 | 22+6+6 | 2 |
| 8 | 6+6+6 | 4 |
| 8 | 9+9 | 4 |
| 9 | 8+8 | 4 |
| 11 | 6+6 | 4 |
| 16 | 1+1 | 4 |
| 17 | none | 12 |

When j=0 the two adjacent splits in each cusp supply both lifts at their distinct right S-neighbors and the reference right count contained only one lift. These four extra signed positions pay both rows. When j=17 all left rotations of the four split sites and at least one near paired site in each cusp are external, paying twelve.

For the four rows with pure size 6, 8 or 9 and positive j, individually fixed components release eight signed left split marks. Otherwise there is an exchanged pair. Any increase of one right position on that pair gains four signed positions in aggregate. With three six-site pure components, a single fixed one also cannot gain just one projective point: the complete reflection-centered six-site inventory through right size 13 has two exposed rooted representatives at size 12 and **none** at 13. Thus only the extremal right sizes 12, 16 and 18 require transfer.

The maximum signed right cost of each cusp is 35, 35, 39 and 47 in the 6+6+6, 9+9, 8+8 and 6+6 rows respectively. Its centers have distance at most 10, 10, 11 and 14 from the nearest of its two adjacent splits by the bound 5+3d. Consequently even the largest value satisfies 14+1+14<30: no left rotation of a cusp source lands in a cusp right neighborhood. The respective extremal pure closed diameters are at most 5,18,16,5. In every row twice the cusp radius plus that diameter is strictly below 47. A pure neighborhood cannot receive images from both opposite cusps. A single escaping marked rotation gives both signed lifts and another two in the reflected cusp. Hence failure would force the entire rotated cusp into one member of the exchanged pair. Any extra fixed hexagon cannot receive even one such image, by reflection.

The 6+6 row with j=11 would put 13 distinct projected sources into 12 positions. The other three rows use the normalized adjacent-split transfer on one extremal shape. The two split centers are u, v=uT^ε with short signed lengths D−2,D−1. The paired sources avoid their right rotations, respect distance from the backward translation ray, and pay the right score including any missing opposite lift at uS,vS,v. The numbers at the cost stage are exact.

| Target size / j | Shape | Markings | Pass distance checks | Minimum score | Maximum allowed |
|---|---|---:|---:|---:|---:|
| 6 / 8 | hexagon | 810 | 54 | 40 | 35 |
| 9 / 8 | first | 334,620 | 51,003 | 36 | 35 |
| 9 / 8 | second | 334,620 | 51,087 | 36 | 35 |
| 8 / 9 | first | 48,048 | 5,062 | 40 | 39 |
| 8 / 9 | second | 48,048 | 5,062 | 40 | 39 |

In the singleton row j=16 the cost cap per cusp is 63 and every center is within 19 of the split set. Start at its two adjacent splits and include three further sites successively along the connected center graph. All five lie within six of a split. Their rotations miss the cusp right neighborhoods since 6+1+19<30. Their reflected mates cannot hit the same singleton neighborhood because 47−12>2. At most one four-point singleton neighborhood can then receive the five images on a given side. The escaping image and its reflected mate contribute the required four signed lifts. These cases exhaust the mixed terminal population 72.

Run `node verify-mixed-terminal-72.cjs` for the partition list, concrete shortened-word checks, six-site reflection test and complete transfer counts. The target throughout is the last comparison of the original signed Cayley graph.
