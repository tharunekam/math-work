# Terminal distances at diameter endpoints

Let R be the number of rare distances, C the number of distinct radii supporting three pairwise nonparallel equal-length displacement vectors at a common site, and T the number of realized positive lengths with missing double. For every finite set of n planar sites,

\[
 n \leq 4 (R+C+1)(2C+1).
\]

In particular, if every pinned radius lies on at most two lines through its site, then n ≤ 4(R+1). Thus n tending to infinity implies a linear lower bound for the number of rare lengths in this class. For sets with bounded C the same conclusion holds with a constant depending only on C.

Choose diameter endpoints a,b with separation D. Neither endpoint can be the midpoint of two distinct sites. If a were the midpoint of x,y then
\[
 \|x-b\|^2+\|y-b\|^2=2\|a-b\|^2+2\|x-a\|^2>2D^2,
\]
contrary to the definition of D. Therefore any three distinct sites at the same positive distance from a have pairwise nonparallel displacement vectors. The same statement holds for b. Every uncertified radius about either endpoint therefore contains at most two sites.

Every closed annulus [t,2t] with t positive contains at most K=T+1 realized lengths. By triangle inequality, each site lies on some circle centered at a or b with radius in [D/2,D]. For either center, the uncertified circles cover at most 2K sites. At most C remaining radii occur; each such circle contains at most 4K sites by the second diameter argument in TerminalPacking.on_circle. It follows that n≤2(2K+4KC)=4K(2C+1). Since every terminal length is rare or certified, K≤R+C+1.

The complete conventional argument applies to arbitrary finite real planar sets. The Lean source is incidence/TerminalDiameterStars.lean and requires precisely the previously staged terminal/star degree chain. Its receipt is pending.
