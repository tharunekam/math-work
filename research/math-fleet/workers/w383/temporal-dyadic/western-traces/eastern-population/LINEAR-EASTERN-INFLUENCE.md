# Linear temporal influence to the east

Let a time window contain n updates at a fixed center z, and let R count the center's 0-to-1 changes on those updates. For every k≥1 the number F_(z+k) of flips in the same n updates satisfies

    F_(z+k) ≤ (10k+2)(R+1).

For the first n rows of the window and every j≥1, the number of disagreements between z and z+2j is at most (20j−1)(R+1). More specifically, there are at most 9j(R+1) black-center/white-eastern observations and at most (11j−1)(R+1) white-center/black-eastern observations. These bounds apply to arbitrary full-line Rule 30 orbits. They also bound the sensitivity of the distinguished singleton's remote temporal traces without deciding the center half-density conjecture.

If a run holds the center black, the proven finite-state descent puts every eastern cell at distance k in its checkerboard state from time 9 ceil(k/2) onward. A finite run is the restriction of the driven half-line with its initial eastern row and permanently fixed boundary, so one may use the same settling estimate no matter what the center does after the run. For even k=2j there are at most 9j mismatches. The number of internal eastern flips for any k is at most 9 ceil(k/2).

If a run holds the center white, let m be the distance to the first black cell of its initial eastern row. An empty right half remains white. Otherwise that first black moves exactly one cell west until it reaches z+1 at time m−1 and remains there. This is the eastern latch in Condrey's zero-trace analysis. Before time m−k, an initially all-white cone separates the k-th site from that first black. After time m−1+9 floor(k/2), black-boundary settling from z+1 forces the new permanent checker value there. For k=1 the latch itself supplies this value at m−1. For even k=2j every mismatch lies in [max(0,m−2j),m−1+9j), containing at most 11j−1 rows. For general k, counting also the edge entering the first possible nonwhite row gives at most k+9 floor(k/2) internal flips.

Partition the n+1 observed rows into maximal constant center runs. At most R+1 runs have either color, and at most 2R+1 updates go between runs. Each black and white pair of run budgets totals 9 ceil(k/2)+k+9 floor(k/2)=10k. Adding the crossing edges gives the first inequality. The mismatch estimate follows by summing the two per-color bounds on the first n rows. In particular, if k grows with n and k(R+1)=o(n), the fraction of temporal flips at distance k is o(1), and at even such distances the number of same-time color disagreements is o(n), so their fraction also tends to zero. This last uniformity in k cannot be obtained by iterating a fixed two-site bound with an exponential loss.

David Condrey, *Finite Configurations Cannot Generate a Constant Trace in Rule 30*, Theorem 2 and its proof, https://arxiv.org/html/2609.09431v1 .
