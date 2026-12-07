# Four blank observations in the Rule 30 diagonal dynamics

Let A and B be binary rows indexed by the integers. One tick takes
`A'_i = A_i xor (A_(i−1) or B_(i−1))` and
`B'_i = B_i xor (A'_i or B_(i−1))`.
These are the two-track equations in the kernel-checked singleton diagonal construction. The two-sided statement below allows arbitrary B. Its one-sided version has A₀=0 and B₀=1 held fixed.

## Classification

Start with A entirely zero. The first track is again entirely zero at times 4, 8 and 12 if and only if B belongs to exactly nine profiles: the two constants, the two alternating rows, or the five shifts of the repetition of 10010. Every such profile has a blank first track at every subsequent multiple of four. For the constants and alternating rows the whole pair reaches the blank fixed point in at most four ticks. On the five remaining rows, four ticks send B_i to B_(i+1). The full pair has temporal period twenty.

On a spatial ring of circumference n≥1, the exact number of initial second rows satisfying all three additional observations is therefore

`2 + 2·[2 divides n] + 5·[5 divides n]`.

## Local four-tick map

For the first additional observation, direct expansion of the four ticks gives the following allowed four-bit words in B, in west-to-east order. The four bits are immediately west of the observed site.

`0000 0001 0010 0011 0100 0101 1001 1010 1011 1101 1111`

Consider their prefix-to-suffix graph on triples. Its bi-infinite paths are the all-zero and all-one rows, the rows with black bits extending indefinitely in both directions and every black gap equal to two or three, and rows with a first black bit preceded by an infinite string of zeros and followed by gaps of two or three. This follows by removing the triple 011 with no successor and 110 with no predecessor. The remaining components are the two constant loops and the recurrent graph on 001, 010, 100, 101. The only transition between components goes from the zero loop to this recurrent graph.

Let X be the positions at the start of a black-to-black gap of length three in a row with black gaps two or three. At time four its black second-row positions are precisely x+2 and x+4 for each x in X, together with the first black site if there was one. For a bi-infinite gap row this follows from the seven allowable five-bit inputs; the three that give a black output on their rightmost site are 00100, 10010, and 10100. At a first black site, its value stays black, and substitution with zeros to its west gives the same formula at the next three sites. In particular consecutive x,y in X produce between the two output pairs a black gap y−x−2=1+2j, where j is the number of intervening length-two input gaps. For that output gap to be two or three, j must equal one.

This gives the anchored triple-return result directly. The first output gap from the fixed boundary to the first pair is x+2. Thus x=0, and every subsequent old gap-three start advances by five. A finite list of such starts would leave an infinite white tail after a black, which fails the four-tick test. The unique anchored input passing times 0,4,8 is the repetition of 10010 with its first gap of length three. Its output first two gaps both equal two, so it fails the next triple-return test.

For the complete two-sided classification at times 0,4,8, the two constant rows and the two everywhere-alternating rows reach the vacuum. An input in the recurrent gap graph with X unbounded in both directions gives the five periodic phases. If X has a first site, the input alternates strictly to its west and has the forced period-five pattern to its east. Its four-tick output starts after an infinite white tail and has first gap two. If the input itself has a first black site, the preceding anchored argument forces the same period-five pattern starting there. The four-tick output has first two gaps two. These two types of interface both fail at time twelve. A nonempty X bounded above cannot pass time eight, since the four-tick output has a last black. This proves the classification.

## Finite certificate and local stability

The accompanying checker tests all 8,192 length-thirteen starting B words using both scalar cell arrays and bit-parallel updates. A word is an edge between its length-twelve prefix and suffix if A is white at its rightmost site at all three sampled times. There are 2,182 edges. Removing every vertex with no entering or no exiting edge inside the current graph gives 416, 99, 33, 20, 13, 11, 10, 9, and 9 surviving vertices. The final nine edges are precisely those of the four periodic models above, including all of their spatial shifts.

This gives a finite stability statement for imperfect inputs. A length-twelve word of B at sites j through j+11 must occur in one of the nine profiles whenever all the sampled tests at sites j+4 through j+19 hold. Those sixteen edges provide eight predecessors and eight successors of the central vertex, enough to survive the eight strict pruning rounds. On a ring, with A initially blank, the number of local B words outside this list is at most sixteen times the sum of the black populations at times 4, 8, and 12. For arbitrary initial A, add twenty-eight times its black population, since the depth-twelve cones of the sixteen tests are contained between j−8 and j+19. The same estimates apply to densities under translation-invariant laws.

For an anchored half-line, direct enumeration gives 1, 2, 4, 4, 2, 0 successful input words on widths one through six. At width five the western-to-eastern words are 10110 and 10111. Width six is therefore the first that rules out four equally spaced blank observations on every anchored input. For the genuine singleton, four half-size agreements spaced by four would force precisely these blank observations once their common tested width reaches six sites.

The finite graph and threshold were evaluated with the supplied JavaScript checker; a separate Scala, Lean or other kernel certification of the complete graph is not included here. These results concern the section of the diagonal dynamics. The registered singleton center-frequency theorem still requires an asymptotic argument.
