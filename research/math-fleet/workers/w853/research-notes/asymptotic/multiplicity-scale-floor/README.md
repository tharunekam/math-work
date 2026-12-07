# A scale floor from multiplicities of row and column entries

Let A be a symmetric order-n matrix with entries in {0,…,n−1}. Suppose every row has at most one zero, at most two entries of any positive value, and A admits a positive symmetric stochastic scale u. Both the natural distance kernel and every permutation of its positive distance labels satisfy these conditions. For every n≥21, n min(u)>5/8.

Set S=∑u, v=u/S, t=S⁻², w=Av/n and b=(1−1/n²)/4. The scaling equations give nvᵢwᵢ=t and t is the harmonic mean of the wᵢ. Every row and column of both A and n−A has unweighted mean after division by n at least b. Indeed below integer d at most 2d−1 entries can occur: for A use one zero and two of every positive value; n−A has no zero and at most two entries of each positive value. The tail sum gives row sum at least floor(n²/4). In particular the uniform average of the wᵢ is at least b. Also 0<wᵢ≤1, whence nvᵢ≥t. It follows from that lower bound on all v that wᵢ≥tb, and nvᵢ≤C=1/b.

More generally, suppose m/n≤vᵢ≤M/n, where m≤1≤M and M>m. Remove the constant mass m/n at each site. The remainder has total mass W=1−m and each atom has mass at most (M−m)/n. For either row of A or its complement, the residual mean after division by n is at least [K W−(M−m)K²/n]/n for any nonnegative integer K, by summing the first K tails. Choose K nearest Wn/[2(M−m)] (where 0≤K≤n). The complete row mean is therefore at least
\[
 F(m,M)=mb+\frac{(1-m)^2}{4(M-m)}-\frac{M-m}{4n^2}.
\]
This both lower-bounds wᵢ and upper-bounds it by 1−F. With m=0, M=C the initial common lower is >.060 even at n=21. Using the *actual* maximum c=n max v in the same estimate at a maximizing site gives t≥cF(0,c)=1/4−c²/(4n²)>.240 for n≥21. The case c=m=1 directly gives the same initial estimate.

If L≤wᵢ≤1−L and 0<L<1/2, then m=t/(1−L) and M=t/L are bounds on nvᵢ. Furthermore wᵢ(1−wᵢ)≥L(1−L), hence 1/t=avg(1/wᵢ)≤(1−avg wᵢ)/[L(1−L)]≤(1−b)/[L(1−L)]. The scale floor itself is n min u≥√t/(1−L). This reduces the assertion to scalar inequalities.

Run `node multiplicity-floor.cjs` for the integer check. Each t≥.391 already has √t>5/8. The checker covers [.240,.391] with 15100 adjacent *closed* intervals. In a cell [t₋,t₊] it replaces m by a rounded-down t₋/(1−L), M by a rounded-up t₊/L, and b by the n=21 lower bound. These give genuine distribution bounds throughout the cell. It rounds every term in F down; n=21 is adverse in its negative correction. It takes at most 100 improvements, with no convergence assumption. A cell is excluded only by L≤w≤1−L, the harmonic-mean inequality, or m≤1≤M; L≥1/2 is impossible here since t≤.391. In the only otherwise degenerate case m=M=1, the previous valid L still controls the scale. The smallest surviving outward square is 265250000000000000/675336077403532281, larger than 25/64.

This verifies the five-eighths input in the large-displacement use of `global-scale-order21.md` without a rearrangement estimate for v. The downstream comparison `log(cap(A)/cap(D))≥(min u)²∑(f(d)−d)²` uses its separate bilinear rearrangement theorem, and the conversion to a permanent comparison uses the natural permanent and van der Waerden bounds.
