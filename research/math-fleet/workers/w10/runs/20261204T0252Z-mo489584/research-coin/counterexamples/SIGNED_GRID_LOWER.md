# A finite-grid proof of the signed lower bound

Let H≥2, q=H−1, α=1/H and D be the positive scaled divisible denominations. For each integer a≥1 suppose that for all sufficiently large integers W (threshold allowed to depend on a), the cell (aW,(a+1)W] contains at least c W^α (a+1)^(α−1) members of D, for one c>0 independent of a. Counting-function regular variation M(X)∼C X^α gives this estimate: for fixed a the normalized cell cardinality tends to C((a+1)^α−a^α), which is at least Cα(a+1)^(α−1) by integrating the decreasing derivative. Thus take c=Cα/2. A direct polynomial-moment proof can supply just the cell lower bounds, bypassing the full Tauberian conclusion.

Fix a target multiplicity K. Choose an integer J, to be fixed in terms of K before W tends to infinity. For j=0,…,J−1 put r=2^j and Y=rW. The interval (Y,2Y] consists of r cells of width W. The lower bound in each is at least c W^α(2r)^(α−1), hence
[
 |Dcap(Y,2Y]|ge c,2^{alpha-1}(rW)^alpha.
]
Only finitely many grid cells enter for fixed J, so a single W threshold suffices. Select all q ordered numerator coins from this interval. If z is their sum and a=floor(z/W)+2, the cell (aW,(a+1)W] is contained in (z+W,z+3W]. Also a+1≤2qr+3≤(2q+3)r. The denominator coin s can be chosen in at least
[
    c(2q+3)^{alpha-1} W^{alpha}r^{alpha-1}
]
ways from this cell. Each signed difference d=z−s is an integer in [−3W,−W]. The number of displays contributed by this j is at least
[
 c^{q+1}2^{q(alpha-1)}(2q+3)^{alpha-1}
 W^{(q+1)alpha} r^{(q+1)alpha-1}=c_*W.
]
The dyadic numerator blocks are disjoint, so there are at least c_*JW displays. All denominations used are at most X=(2q+3)2^J W. Discarding nonoptimal or repeated q-words together with every possible denominator costs O(M(X)^q polylog X)=o(W) for fixed J, using M(X)=O(X^α). Every surviving (d,s) identifies at most q! orderings of its genuine rank-q optimum. Choose J with c_*J>8Kq!, and then choose W large. Since there are at most 2W+1 negative d under consideration, at least KW incidences remain on offsets with K or more different denominators. The uniform signed bad-link estimate of L(X)=polylog X partners per offset gives at least KW/L(X) rich offsets. At fixed J the ratio W/X is constant. This yields the required lower bound on the subsequence X=(2q+3)2^J W, which suffices against the all-X upper bound.

Both choices of q and J are finite and precede W→∞. The proof uses only finite sums and powers after the cell lower bound is available.
