# A contiguous 0.1% of each sufficiently long prefix exceeds the unit cubic

Let a be an increasing B₃ sequence of nonnegative integers with one-based ranks. Write B=2^120 and s=floor(B/960). For every N≥64(B+s), the rank interval [1,N] contains a consecutive block of at least floor(N/1000)+1 indices j for which a(j)>j³. In particular such indices have lower natural density at least 1/1000.

## An additive rank offset

Use the 694 decreasing bins whose integer endpoints K run from B down to zero. For rank bin j use the physical cap D(j)=(K(j)+s)³. The 696 physical test endpoints are sums D(j)+D(k) for the indicated bin indices. They are listed independently of the rank endpoints. Padding the ranks with one zero-width bin reconciles the 696 physical levels with the 694 nonempty rank bins. The construction of the decreasing K ensures exact endpoints even in the last bin.

Let w(j)=K(j)−K(j+1), let C be the vertex charges and G the physical test heights from the data file, and set h=2^282. For the ordered pair (j,k), choose the greatest level u with D(j)+D(k)≤T(u), and let v(j,k)=floor(sqrt(2(C(j)+C(k)))). Define

* Q=Σⱼ w(j)C(j), M=max C(j).
* E=Σᵤ(T(u)−T(u+1))G(u)²+(T(last)+h)G(last)².
* S=Σⱼₖ w(j)w(k)v(j,k)G(u).

The finite charged rank-bin inequality requires (hS)²≤(8h²Q+16B³Mh)E whenever an injective B₃ row satisfies the physical caps. The primitive same-discrepancy packing applies with charge 4C because 2v(j,k)²≤4(C(j)+C(k)). The shared-coordinate contribution has at most 4B³ oriented records of weight at most 4M. The box smoothing gives the two factors h² and h respectively. Squared Cauchy–Schwarz against the physical test supplies the factor E. This is the inequality of ChargedGeometricCertificate.necessary.

The integer data violate that inequality. The floor of 10^9 times the squared-signal/upper-energy ratio is 1001919842, exceeding one billion. The replay checks the maximal square root, physical cutoffs, test monotonicity, charges and all 481,636 ordered pair contributions.

## Scaling and consecutive ranks

For each positive integer t multiply K by t and all physical quantities D,T,h by t³. The signal S scales by t², charge Q by t and norm E by t³. The squared signal and primitive upper term both scale by t^10. The shared-coordinate term scales by t^9. Thus the strict separation survives every positive integer t.

If a(i)≤(i+ts)³ held throughout 1≤i≤tB, then a rank in bin j, where i≤tK(j), would meet its dilated physical cap t³D(j). The separation forces an index i in [1,tB] with a(i)>(i+ts)³. Since a is increasing, a(j)>j³ at every index j in [i,i+ts].

Given N≥64(B+s), take t=floor(N/(B+s)). The block ends at most at t(B+s)≤N. Also 64N<65t(B+s)≤64·1000·ts. The last inequality is a separate exact integer check, including the floor in s. Hence the interval contains at least floor(N/1000)+1 indices and is already inside the given prefix.

Run `node additive_cubic_runs_1000.mjs` beside the data file. The claimed finite theorem has an integer-verified certificate and the argument above. Its full input-table Lean specialization is pending. The general upstream Erdős question asks for arbitrarily large cubic prices.
