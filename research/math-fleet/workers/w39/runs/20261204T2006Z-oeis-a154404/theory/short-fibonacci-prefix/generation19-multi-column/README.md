# Simultaneous Fibonacci columns and central Catalan valuations up to logarithmic prefixes

Generation 19, 2026-12-08 UTC. Unconditional written deduction from earlier W39 estimates, not independently analytically reviewed or Lean-checked. In particular the full Hou–Zeng conjecture is not proved.

## Statement

Write L=log X, u=log L, T=max{t:C_t<=X}, m=floor(log_2(T+1)). Fix D>0, choose any nonempty set of B distinct integer weights |w-m/2|<=D sqrt(m), and use the complete strata A_w={1<=t<=T:popcount(t+1)=w}, with valuation v_2(C_t)=w-1. For sufficiently large X and every integer 4<=K<=floor(L/(4 log 2)), fix either target parity.

There are at least c_D X K/(K+u) integers n of that parity in [X/2,X] for which at least max(1,c_D K/u) distinct registered Fibonacci indices 2<=s<=K each admit at least c_D B of the chosen valuations, each with at least c_D sqrt(u) distinct odd prime summands p in n=p+F_s+C_t. Moreover all the prime sets for all the selected (s,w) cells can be chosen pairwise disjoint. Constants can be decreased to cover integer rounding.

Consequently for K>=u a positive fraction of each parity has at least c_D K B/sqrt(u) distinct odd prime summands, with the stated distribution in both indices. With all central weights B comparable to sqrt(u), K comparable to L, this yields Omega_D(L/u) distinct Fibonacci indices each supporting Omega_D(sqrt(u)) central Catalan valuations, each cell supplying Omega_D(sqrt(u)) distinct primes, disjoint even across different columns. At least a constant fraction of the chosen B weights also have good cells in a constant fraction of the selected columns (not necessarily the same columns for different weights). No assertion of a complete Cartesian rectangle is made.

## 1. Uniform extension of the cross-column estimate

Use w(d) for the singular product over odd primes q dividing nonzero d of (q-1)/(q-2), distinct from a weight index. Let A be the union of the B central strata, J=|A| comparable to B L/sqrt(u). By generation 15 equation (1), the row miss proportion for each odd q<=Y=ceil(2+L/log 2) is O_D(exp(-c u/log q)), uniform also on this union. Section 1 of [generation 18](../generation18-cross-column/README.md) therefore gives, for distinct Fibonacci columns s,r and a=F_s-F_r,

    sum_{t,j in A, a+C_t-C_j != 0} w(a+C_t-C_j) <<_D J^2 w(a).

This proof requires only 0<|a+C_t-C_j|<=2X and a != 0; it has no prefix restriction K<=u. Indeed F_s<=2^K<=X^(1/4), so the size condition holds in the larger range here.

To sum w(F_s-F_r), use [generation 10 equation (1)](../generation10/README.md) with moment k=1 at auxiliary size 2^K (or an enlarged fixed auxiliary size when K is bounded), b=F_s and the consecutive interval r=2,...,K. The auxiliary log log scale is O(log(2K)), NOT u. Hence the bound is O(K+log(2K))=O(K) per s, uniformly for all K under consideration. Summing gives O_D(K^2 J^2) total weight. For each fixed ordered s!=r, an equal shift pair (t,j) must have |F_s-F_r|=C_large-C_small, placing C_large in (|a|,2|a|], which has at most one positive Catalan value by the factor-two growth; the smaller is then determined.

Let r_s(n) count indexed witnesses with s fixed and t in A, on the target parity and dyadic interval. Apply the uniform two-prime upper sieve of generation 10 to unequal shifts; equal shifts contribute O(X/L) per ordered column pair. Since J^2/L tends to infinity, the resulting bound is

    M_cross := sum_n sum_{s!=r} r_s(n) r_r(n)
       <<_D X K^2 J^2/L^2 + X K^2/L
       <<_D X K^2 B^2/u.                                     (1)

Here r_s counts distinct primes because C_t is strictly increasing on the registered positive indices. The off-diagonal bound is an upper sieve estimate, not an assumed prime-pair asymptotic.

## 2. Good-column sets uniformly in the longer prefix

For large X each selected central Catalan is even. The admissible Fibonacci parity gives a set S of indices in [2,K] of size comparable to K, including K=4. For each s in S and weight w let r_{s,w}(n) count the prime witnesses in that cell.

The proof of generation 18 section 3 for a fixed s extends without change of constants except that the small Fibonacci estimate is now F_s<=X^(1/4), sufficient for the uniform PNT first moment. Explicitly, all but O(sqrt(J_w)) selected Catalans satisfy C_t<=X exp(-sqrt(J_w)) by factor-two growth, where J_w=|A_w| comparable to L/sqrt(u). Thus the retained shifts F_s+C_t=o(X) uniformly; each contributes asymptotically X/(2L) odd primes on the dyadic interval, automatically giving the chosen target parity. The other rows each contribute O(X/L). So M_{s,w}=sum_n r_{s,w}(n) is comparable to X J_w/L uniformly in s,w. The diagonal and two-prime sieve, with w(d)<<u for nonzero d, give sum_n r_{s,w}(n)^2 <<_D X J_w^2 u/L^2.

For fixed sufficiently large A0 take Q=exp(c u/A0) with c the constant of the normalized miss bound, decreased to <=1/2. Let U_s be the set of n in [1,X] such that n-F_s>0 and n-F_s is coprime to all odd primes <=Q. Complete residue blocks and Mertens give |U_s|<<_D X/u, uniformly in the translate, since the wheel modulus is X^{o(1)}. The generation 15 reciprocal-prime miss estimate gives sum_{q<=Q} (J_{w,q}/J_w)/q <<_D exp(-A0). A witness outside U_s must have q dividing p+C_t, hence either p=q or q misses C_t and p=-C_t mod q. Brun–Titchmarsh and the trivial exceptional count J_w Q give an outside mass at most M_{s,w}/4, by choosing A0 large and then X large. The argument is uniform in s because the dyadic translated prime interval is contained in [1,X], and all actual witnesses have n-F_s=p+C_t>0.

Choose tau_w=c'_D J_w u/L comparable to sqrt(u) with c'_D small. On U_s targets with r_{s,w}<tau_w carry at most M_{s,w}/4. Cauchy–Schwarz and the second moment show |H_{s,w}| >= a_D X/u for H_{s,w}={n in U_s intersect [X/2,X] of the chosen parity: r_{s,w}(n)>=tau_w}.

Sum these B indicator functions on U_s. Their total is >=a_D B X/u, each point contributes <=B, and |U_s|<=b_D X/u. Thus for delta=min(1/2,a_D/(2b_D)) there are >=(a_D/2)X/u points in >=delta B of these sets. Call their set H_s. Every n in H_s has at least delta B good cells in column s and r_s(n)>=tau=c''_D B sqrt(u). Also |H_s|<=b_D X/u. By (1),

    sum_{s!=r in S}|H_s intersect H_r| <<_D X K^2/u^2.      (2)

## 3. Many good columns at once (rather than only a union)

Put h(n)=sum_{s in S}1_{H_s}(n). The first moment is >=a X K/u, with a>0 depending only on D, and by (2) its second moment is O_D(XK/u+XK^2/u^2). If h(n)<aK/(2u), all such n together contribute at most aXK/(2u) (there are at most X integers in the interval for X large). Hence the set G={n:h(n)>=aK/(2u)} carries at least half the first-moment lower bound. Cauchy–Schwarz proves

    |G| >>_D (XK/u)^2 / (XK/u+XK^2/u^2)
        = Omega_D(X K/(K+u)).

Since h is integral and the threshold is positive, every such n has at least max(1,aK/(2u)) good columns. This is the new multiplicity conclusion from (2) for the longer range: no claim of independence or near-total support is needed.

For each n in G take its h(n) good columns and all their good cells. There are >=delta B h(n) cells. Each column has >=delta B weights; counting by weights, if fewer than delta B/2 weights occurred in >=delta h(n)/2 columns, the total would be strictly below delta B h(n) (rounding can be handled by weakening constants). Thus many weights also occur in many columns. No biclique assertion follows from this count.

## 4. Globally disjoint prime allocation across cells

At fixed n a prime p is in at most two different cells, since n-p has at most two registered indexed Fibonacci–Catalan pairs by the kernel-verified global shift multiplicity two (run 47455448417). Within a cell distinct t give distinct primes. Apply the Euler balancing argument of generation 16 to the cells themselves, not just the strata: assign singly owned primes directly; draw one multigraph edge for each prime shared by two cells; add a dummy vertex joined to each odd-degree vertex. All degrees become even, so orient Euler circuits cyclically and assign each real edge's prime to its head. On removing dummy edges every cell with d shared and b single primes keeps at least floor(d/2)+b>=floor((b+d)/2). Thus each good cell retains Omega_D(sqrt(u)) primes and they are pairwise disjoint across all selected cells. Multiplying the cell and column bounds proves the statement.

## Verification and limits

The regression audit allocates primes from actual registered representations at 2048 sampled targets in [500000,1000000], using an exact Eratosthenes sieve, and from 4096 seeded synthetic incidence systems. It checks membership, disjointness, at-most-two ownership and the floor-half guarantee. It is a finite check of allocation bookkeeping only. The analytic inputs (ordinary PNT, Mertens, Brun–Titchmarsh, two-prime upper sieve and digit miss bound) and attribution are those in generations 10, 15, 16 and 18. The new work extends the cross-column control to K of order log X, takes a second-moment threshold on the number of good columns, and balances prime allocations across both indices. It does not resolve the short-prefix support threshold gap or the universal original target, and makes no claim of independent analytic review or novelty beyond these worker notes.
