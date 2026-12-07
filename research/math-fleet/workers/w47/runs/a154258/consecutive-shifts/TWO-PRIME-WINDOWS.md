# Sharp interval bound for two prime witnesses

Let S be the eligible Fibonacci shift set in CONSECUTIVE-SHIFTS.md. For two arbitrary integer anchors x and y of the same parity, consider offsets j starting at zero for which at least one of x+j and y+j belongs to S.

| Anchor parity | Longest possible initial run | All extremal unordered pairs |
| --- | --- | --- |
| Even | 17 | {−4,2}, {−2,2} |
| Odd | 16 | {−3,3}, {−1,3} |

It follows that among any 18 consecutive A154258 inputs, two specified odd primes cannot witness a representation at every input. A run of 17 using just two odd primes occurs exactly when its beginning n has n−2 odd prime and at least one of n+2 and n+4 odd prime. For even n, a run of 16 using two odd primes occurs exactly when n−3 is odd prime and so is at least one of n+1 and n+3. Examples attaining the sharp bounds are n=5 through 21 using 3 and 7, and n=8 through 23 using 5 and 11.

For fixed n and odd primes p,q, put x=n−p and y=n−q as integers, allowing negative anchors. The two membership masks are calculated independently. Their bitwise union records which individual inputs can use p or q. This argument bounds simultaneous representations with two prime summands available. It has no general implication that any specified input lacks a representation.

The finite computation uses the Fibonacci carry arithmetic of the one-prime result for offsets 0,…,17. The absorbing threshold is 44, since 2·44−2 is greater than 5·17. The input phase gives the parity of each Fibonacci denomination and thus of x. A small-word tag separates values 0 through 4 from all larger nonnegative values. The search visits the complete graph on both digits. For each terminal it records an 18-bit mask and every possible small-word tag at that mask. Nonnegative offsets always have a sufficiently high common zero padding to expose every actual representation in the finite window. Shorter padding can add subset masks to the search; the bound holds even for this larger collection, and every reported extremal pair is also checked directly from finite Fibonacci values. Negative x from −19 through −1 are evaluated directly, and more negative x give the empty mask of the appropriate parity.

The complete tagged calculation has 25,856 states and 51,712 directed transitions. There are 120 even and 121 odd masks including negative anchors. The exact upper bound and all maximizers come from checking the union of every unordered pair. A stock Lean proof of this second graph is pending.
