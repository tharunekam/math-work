# Near-2/5 Razborov slack for a fixed 16-vertex graph

This note refines the two R0 mixtures in the upstream proof of continuous_razborov_two_fifths. It closes only the beta<r branch for alpha>=39999/100000; the beta>=r branch is not solved.

Let I maximize independent mass alpha, r=1/2-alpha, R1 be vertices outside I with I-neighbor mass >alpha/2, and R0 the rest. Write m1=w(R1)<=alpha (R1 is independent), r1=1/2-m1>=r, m0=w(R0)=r+r1. Set p=r/m0 and q=r1/m0. Let e1 and e2 count one orientation of the I/R0 and R1/R0 edge masses, respectively, and d0 the ordered internal R0 energy. The two complementary fractional halves have ordered energies C1=2p e1+p²d0 and C2=2q e2+q²d0. Let beta be the maximum independent mass inside R0.

F1 is e1+e2+d0<=alpha*m0. This follows by summing total neighbor masses <=alpha over R0. In beta<r, F2 can be sharpened from e1<=alpha*r to e1<=alpha*beta because each I-vertex's R0 neighbors form an independent set in R0. Put F=alpha*m0-e1-e2-d0 and G=alpha*r-e1; F,G>=0 in this branch.

The upstream hcomb identity is equivalently the following exact weighted average:
    [r1(2r+r1)/m0²] C1 + [r²/m0²] C2
      =4alpha*r²*r1/m0² -(2r²r1/m0³)F -(2rr1/m0²)G.
The bracketed coefficients are nonnegative and sum to one. Consequently min(C1,C2)<=alpha*r*(1-((r1-r)/m0)^2), and retaining G>=alpha(r-beta) improves the right side to 2alpha*r*r1*(r+beta)/m0². If both C1,C2>1/25, then in particular beta>2/(25alpha)-r, and lambda=(r1-r)/m0>=0 satisfies lambda²<(alpha*r-1/25)/(alpha*r).

Now assume 39999/100000<=alpha<2/5. Writing alpha=2/5-u, 0<u<=1/100000, gives alpha*r=1/25+3u/10-u²<=40003/1000000. Thus lambda²<3/40000<1/115², whence m0=2r/(1-lambda)<230r/114. This also shows m1=1/2-r1>0; I has positive mass too. Therefore R0 has at most14 of the 16 vertices.

If C1,C2>1/25, divide their inequalities by respectively 2p,2q (both positive), add, use p+q=1, and apply F1:
    d0 < 2alpha*m0 - 1/(25pq)
        <= 2alpha*m0 -4/25
        <= (460/114)*(40003/1000000)-4/25
        = 8069/5700000.
Here pq<=1/4.

On the other hand, remove the lighter endpoint of an arbitrary remaining positive edge of R0, repeatedly until the positive support is independent. At most13 vertices are removed (one must remain if the initial support is nonempty). The charges are distinct original edges because each charge is removed with an endpoint, and the square of the removed weight is at most the product on that charged edge. Removed mass is at least m0-beta. Cauchy-Schwarz gives (m0-beta)^2<=13*d0/2. Since beta<r and m0=r+r1, d0>2r1²/13>=1/650, contradicting the upper bound. Hence one of C1,C2 already solves this near-boundary branch.

At alpha=2/5 a unique maximizing independent base can nonetheless be a dead end in the complementary beta>=r branch. The exact companion replay uses weights [0,2,0,0,2,0,2,0,2,3,3,2,2,2,0,0]/20. The unique inclusion-maximal independent mask of weight8/20 is I=2416, and every other maximal independent mask has mass at most7/20. Every positive outside vertex has I-price at least4/20, so any half saturating I costs at least1/25. Here beta=5/20 and R0 has mass10/20. This is not a counterexample to the sparse-half theorem: mask5392 with pivot6 and residual1/20 has ordered energy14/400, complement16/400. All maximal sets and concrete energy values are checked by exact integer arithmetic.
