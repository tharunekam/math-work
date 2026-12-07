# Uniform approximation by the three stationary Rule 30 rows

Let x be any full-line Rule 30 evolution. Observe n consecutive rows, let R count the center's 0-to-1 changes between these rows, and choose integers L≥0 and K≥1. In all except at most

    (9K + max(K,L) + 2L)(R+1)

rows, the *entire* spatial interval [z−L,z+K] is the restriction of one of the following three stationary full-line configurations: all white, the alternating checker with z black, or the alternating checker with z white. An entire observation block of h consecutive times agrees with a single one of these time-independent configurations except at at most

    (9K + max(K,L) + 2L + 3(h−1))(R+1)

of its starting times. These are joint estimates on the block. They give error o(n) whenever (K+L+h)(R+1)=o(n), including when all three dimensions grow. The local Rule 30 update directly fixes the three configurations; they are also its only fixed configurations. Indeed a black cell must have a white left neighbor, and at every white cell the two neighboring bits agree. A pair of zeros forces zeros in both directions, and in its absence the row alternates.

## Reconstruction

The local inverse x(t,i−1) = x(t+1,i) XOR (x(t,i) OR x(t,i+1)) determines the preceding column. In particular, if the center column on rows t through t+L and the first eastern column on rows t through t+L−1 match a stationary row, then row t through distance L to the west matches it. This follows by applying the inverse to the center on successive time rows, then to the newly obtained column on a time interval one shorter, and repeating. For L=0 only the center observation is used.

Partition the observation interval into its monochromatic center runs. In a black run, number its first row 0. Discard the first 9⌈K/2⌉ rows and the last L rows. On the rest, the exact nine-step eastern settling bound successively applied to adjacent pairs gives the entire alternating eastern prefix. In particular the first east cell is white through the required future rows. The inverse recovers the western checker through distance L.

In a white run let m be the distance to the first initially black eastern site, if one exists. Before time m−1 it advances west by one per step across the white interval, since a white cell with a white left neighbor copies its right neighbor. At m−1 the first east site is black, and it remains black while the center is white. If the run terminates sooner, only the preceding part is used. For t < m−max(K,L), all sites from 0 through K are white and the two temporal columns required by the inverse agree with the all-white row. For t ≥ m−1+9⌊K/2⌋ the latched black site has forced the alternating prefix through K, including the case K=1 where the latch suffices on its own. If t is outside the last L rows of the run, western reconstruction gives the same alternating checker. For m absent the entire eastern half stays white, so only the last L rows need be set aside. There are at most max(K,L)−1+9⌊K/2⌋ unclassified rows around a finite arrival, and at most L discarded terminal rows in addition.

There are at most R+1 runs of either color, which gives the stated first constant. There are at most three good time intervals per pair of black and white runs, each bearing a single fixed pattern. At most h−1 further starting times are lost at the end of each good interval. This proves the block estimate.

For any sequence of windows with R/n tending to zero, every weak limit of the empirical spacetime distributions centered at z is a mixture of the three stationary spacetime configurations. For instance, assign observed starts in each good phase to the corresponding stationary atom, and charge discarded starts as a total variation error on any specified finite band. If the center and first eastern black frequencies converge, these are exactly the masses of the two corresponding black-centered and black-eastern atoms, respectively. The third mass is their complement. No premise of sparse center changes has been established for Wolfram's distinguished singleton orbit.

The fixed-distance extreme-density analyses precede this estimate on this worker. David Condrey's eastern latch and inverse west profile occur in Theorem 2 of *Finite Configurations Cannot Generate a Constant Trace in Rule 30*, https://arxiv.org/html/2609.09431v1 . The nine-step black-boundary table, direct maximal singleton witness, finite orbit test and Lean settling candidate are adjacent to this note. The joint growing-window estimate above is a mathematical deduction. The exhaustive finite replay is a regression check and the whole estimate has no Lean receipt at this point.
