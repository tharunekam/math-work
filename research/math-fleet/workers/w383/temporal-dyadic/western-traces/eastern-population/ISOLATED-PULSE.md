# An isolated black center pulse has two eastern black responses

Let b(t) be the center cell and a(t) the cell two places to its east in an arbitrary Rule 30 evolution. The following three statements describe the response to a temporal input at the center. All times refer to the pre-update row.

1. If b(0),…,b(9) are white, b(10) is black, and b(11),…,b(30) are white, then the first five eastern cells in row 31 are 10101 (listed from west to east). This five-bit prefix remains unchanged throughout any additional white-boundary updates.
2. If the five sites immediately east are already 10101 at a black pulse p and the center is white afterward, the successive three-bit eastern prefixes at p,…,p+4 are 101,001,011,110,101 (west-to-east order). In particular the black observations at distance two occur precisely at p+2 and p+3. The last three-bit prefix is fixed throughout any further white updates. The result over a finite white run is understood up to the next pulse.
3. On a window of n rows, write B for the number of black center observations, A for the corresponding black observations two places east, and E_j for the number of gaps at most j between consecutive black center observations *within this window*. Then, with D=3+E_20+E_10+E_3,

       2B − 2D ≤ A ≤ 2B + 10D + 6.

   Consequently on any sequence of windows with B→∞ and E_20=o(B), one has A/B→2. In particular any sequence attaining a limiting ratio greater than two must have a positive fraction of pulses within twenty ticks of their predecessor. This condition applies to the registered singleton if verified on that orbit. Its actual pulse-gap distribution and center frequency remain open.

## Proof

A nine-bit state records the current cells at eastern distances 1 through 9. At each transition allow either value for the unknown tenth bit, so every genuine spacetime trajectory is covered. Encoding the nearest bit as the least significant bit, the new state is

    ((2s+b) XOR (s OR floor(s/2) OR 256e)) mod 512.

Start with all 512 possibilities. The indicated 31 center inputs leave exactly 15 states, all congruent to 21 modulo 32. The independent reverse check starts with all 496 states disobeying this congruence. The successive predecessor sets are evaluated using the literal Rule 30 truth table at each of the nine sites and are empty after all inputs have been unwound. The two calculations and every intermediate reachable mask are in the accompanying script and JSON. Directly updating 10101 under the white center fixes it without any condition on the sixth site. Under a single black tick, followed by white, the observed low-three-bit masks are 5,4,6,3,5 independent of the initial sixth bit and all further exterior bits. The final low-three-bit mask is itself white-boundary invariant. The stated word orientations correspond to the least-significant bit on the left.

For the count, split the observation window into an initial white block and one block for each black center observation, ending just before the next black or at the end of the window. The already kernel-verified two-site bound A≤6B+6 gives at most six eastern black observations on the white prefix and at most twelve on each one-black block. Set aside the first two one-black blocks and the last one when they exist. An interior block starting at p_i has exactly two eastern black observations provided p_i−p_(i−1)≥21, p_(i−1)−p_(i−2)≥11, and p_(i+1)−p_i≥4. Indeed the previous pulse has ten white ticks before it, its next twenty ticks are white, and any remaining white ticks preserve the checker prefix until p_i. The next pulse comes after both eastern responses. Thus no more than D one-black blocks remain undetermined. Each such block contributes between zero and twelve; the two-sided bound follows. In particular the weaker constants −6(E_20+1) and +30E_20+36 suffice when only the single gap statistic is retained.

The finite tables have passed two direct algorithms. The orbit-to-state map, 31-tick reset and exact two-hit response have passed strict kernel checking. The separate count from the gap list is a written consequence of these calculations and the existing finite-window two-site estimate. No optimality of the 31-tick synchronizing word is claimed.

## Every fixed even distance

Let k=2j≥2 and set T(u)=7+9⌊u/2⌋, G(k)=T(k+T(k)). Let α_k be the total number of eastern-site-k black observations after a single center black pulse at time 0 into the white-centered stationary checkerboard, with the center subsequently white. This is a finite integer. The forward masks in the table already force the first east cell to be black at time p+7 for any pulse p preceded by ten white ticks and followed by six white ticks. The latch persists. Applying the nine-tick black-boundary theorem from that cell shows that the first u eastern cells are in their checker phase by p+T(u), and stay there while the center stays white. In particular only times 0 through T(k)−1 can contribute to α_k. The earliest discrepancy from the checker at site k is exactly time k: an input flip at the western edge of a backward light cone propagates to the next rightmost site by left permutativity. Thus α_k≥1.

Suppose p_i−p_(i−1)≥G(k), p_(i−1)−p_(i−2)≥11, and p_(i+1)−p_i≥T(k). At pulse p_i the entire eastern prefix of length k+T(k) is checker by the preceding reset. The prescribed center and this prefix determine site k through the next T(k)−1 rows by unit propagation speed. These are exactly the reference pulse observations. At time p_i+T(k) the site has settled again (if the next pulse occurs exactly then, the block has already ended). Hence this one-black block contributes exactly α_k. An arbitrary one-black block contributes at most 11j counts: at most one in its first row, then at most 11j−1 in the white run by the single-front bound in LINEAR-EASTERN-INFLUENCE.md. The initial all-white block contributes at most 11j−1. For D_k=3+E_(G(k)−1)+E_10+E_(T(k)−1) it follows that

    α_k B − α_k D_k ≤ B_(z+k) ≤ α_k B + (11j−α_k)D_k + 11j−1.

In particular the ratio at distance k tends to α_k when B→∞ and E_(G(k)−1)=o(B). These are genuine cross-site asymptotics under explicit sparseness of short center gaps. They do not follow from small B/n alone. The companion deterministic calculation reports α_2, α_4, … up to α_128 and the last contributing time. The first eight values are 2,4,6,5,8,13,15,9. The general proof is written; appended coverage-table and local kernel gates are tracked individually.
