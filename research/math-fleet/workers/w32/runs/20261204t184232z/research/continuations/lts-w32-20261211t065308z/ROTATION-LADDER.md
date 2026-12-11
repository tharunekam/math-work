# Gaussian rotation ladders: exact cross-support transport and no-amplification theorem

Research only; generation 130, run lts-w32-20261211t065308z. Prior committed head 50243c26f78e47e698b8929e86ec95deb6b4c9ac. Exact root remains open. This is an ordinary proof, not a claim of historical novelty.

## 1. Exact palette decomposition for full rotation ladders

Fix an odd split prime q=pi*conj(pi) in Z[i]. Let A0,B0 be disjoint finite Gaussian-integer point sets, each of size N, with every point a q-unit (q does not divide its norm). Fix k>=1 and define G_j=pi^j conj(pi)^(k-j), 0<=j<=k. Set A=union_j G_j A0 and B=union_j G_j B0. The Gaussian valuations at (pi,conj(pi)) are exactly (j,k-j) for every point in layer j, so layers are disjoint, both colors have n=(k+1)N points, and the colors are disjoint. All G_j have the same norm q^k. In particular the radius is multiplied by q^(k/2).

Suppose the base normalized squared distances are integer after division by Q, coprime to q; for the general result take Q=1. For the square-oriented application below Q is a squarefree product of split primes distinct from q, and all the transformed distances also have norm divisible by Q.

For j>=l and d=j-l the *actual* mixed edge factors as
    G_j a-G_l b = pi^l conj(pi)^(k-j) (pi^d a-conj(pi)^d b).
For j<=l the corresponding expression has pi and conj(pi) interchanged. Let D_0 be the base normalized norm palette. For d>0 let D_d be the union of the actual normalized palettes of (pi^d A0, conj(pi)^d B0) and (conj(pi)^d A0, pi^d B0). Then the full lifted palette is exactly
    disjoint union_{d=0}^k q^(k-d) D_d.                       (1)
Indeed for d>0 the residual vector is nonzero at both split components of q: at pi the first term vanishes and the second is a unit, and at conj(pi) conversely. Thus every label in D_d is a q-unit. The valuation of an actual lifted label is exactly k-d when d>0, and at least k for d=0. Every listed label is attained because every signed difference occurs in the full ladder. Equation (1) is equality of attained sets, not an upper envelope. Each signed profile and each fixed base edge is transported across k+1-d distinct layer pairs. This includes every off-support base edge, not merely within-group edges.

In particular
    K = sum_{d=0}^k |D_d| <= (2k+1) N^2.
This permits actual linear-in-k complete palettes for fixed base size. It does NOT establish a root solution. For every d, each of the two transformed pairs consists of disjoint N-point planar sets (for d>0 disjoint by opposite q-valuations); common normalization by Q is a similarity. Consequently
    K >= (k+1) F(N).                                      (2)
Thus an improvement at size n=(k+1)N forces at least one actual transformed base pair to improve at size N:
    min_d |D_d|/ (N/sqrt(log N)) <=
         K/(n/sqrt(log n)) * sqrt(log N/log n)             (N>1).
If N stays bounded, (2) gives a linear lower bound with positive constant, so a root-scale ladder sequence must have N->infinity. Replication along a full ladder cannot by itself remove the logarithmic gap. This extraction is a sequence result, not an all-n construction.

The same proof works for a full multidimensional box of independent split prime powers: each coordinate gives the absolute index difference and a separate rational prime valuation; for zero differences the valuation is at least its exponent. A nonzero coordinate is a unit at its two split components, because factors from the other primes are units there. Distinct absolute difference vectors therefore have disjoint attained palettes. For a full box of L layers the complete palette is at least L F(N). This does not address irregular exponent masks without a full box; the argument requires every difference profile in the box.

## 2. Projection-preserving amplification obstruction in the square-oriented model

Use the hypotheses of generation 129 SUPPORT-GRID.md Section 1. The A-side points have selected square factors U_h^2 and complementary components nonzero, B=QZ has exact rational support R(z) and no one-sided components, and q is outside Q. Multiplication by G_j preserves every square orientation and every exact rational support, since all G_j are coprime to Q.

For an occupied word h and support R, write L_{h,R}=R U_h C_{h,R} Z[i], where C selects the factors over R, and let c_{h,R} be the number of its occupied cosets in the BASE support quotient Z_R. The generation 129 primitive-secant argument puts every actual pinned equal-distance fiber within one such coset. Multiplication by G_j induces an automorphism of the finite quotient by L_{h,R}: its Gaussian prime factors lie outside Q, so Bezout provides a multiplicative inverse modulo L_{h,R}. Each lifted copy of Z_R has exactly c_{h,R} occupied cosets. In particular ANY A pin of word h has at least c_{h,R} attained labels from that copy.

Choose an A pin in endpoint layer 0. The q-valuation separates all B layers (k-j for j>0, at least k for j=0), and the exact target prime support separates all R inside each layer. Hence
    K >= (k+1) max_{h occupied} sum_R c_{h,R}.              (3)
This holds without a radius bound on the lifted configuration. If a base word has injective support projections (as in the prior grid and all seven new experiments), (3) gives K>=n. Merely increasing ladder length cannot repair poor base projection load, even if the lifted radius now permits long isotropic secants.

## 3. Positive balanced subperiod configurations with separated growing support blocks

Take disjoint nonempty blocks of odd split primes with products R,S, excluding q=5, and a further split buffer T. Let Q=RST and m=2^omega(Q). For every orientation word take A_h=U_h^2 W_A with a common finite mask of J>=3 Gaussian integers of norm coprime to qQ. Take N=mJ (even), B0=Q R W_B union Q S W_B, with W_B of size N/2 and norm coprime to qQ. The A groups are disjoint by their selected components; B support distinguishes its groups, and A and B are disjoint. No dependence on the primality of auxiliary moduli other than the actual split primes is needed.

For an explicit asymptotic choice put M=2qRS. Choose W_A of size J from points 1+M x+i M y including 1,1+iM,1+2iM, with bounded integer x,y. Choose W_B of size N/2 from points 2(1+M x+i M y). For fixed R,S,J the chosen coordinates are independent of T, and T larger than all their positive norms ensures units at T. A points have odd norm and B points even norm. All mixed normalized norms have exact B support by the split-component calculation in SUPPORT-GRID.md, also after arbitrary ladder multiplication. Varying the three A heights in the same layer and at a fixed B pin gives normalized second difference q^k 2Q M^2. Any prime divisor of the common gcd is thus in {2,q} union primes of Q. The prime 2 is excluded by opposite norm parity, each p|Q by choosing the support not containing p, and q by an extreme-layer edge. Thus the full normalized squared spectrum is primitive. Dividing by Q is a real similarity, not a claim of integral normalization.

The raw radius is at most q^(k/2) Q max(max|W_A|, R max|W_B|, S max|W_B|). After choosing R,S,J,k, arbitrarily large split T makes this arbitrarily small relative to Q^2; it also makes every base support diameter squared less than Q R_support^3, so all base projections are injective. Choose two separated growing prime blocks with growing weighted sums log(p)/p using PNT in arithmetic progressions, then k,J growing and a sufficiently large T. This gives primitive subperiod, many orientation groups, and genuine transport of all base profiles including cross-support labels. The necessary inequality (3) nevertheless proves K>=n along this family, irrespective of the growth of k. It is a positive transport mechanism, not a positive solution of the balanced asymptotic.

## 4. Exact finite evidence and limitations

rotation-ladder.js uses square-shell enumeration instead of the asymptotic explicit masks (to keep coordinates small), q=5, primes 13,101 and 13,17,101,109, and the committed buffer 100000880001937. Seven configurations have n=96,160,224,384,640,896,768. Every complete mixed edge is counted, every label's target support and q valuation are checked, the signed profiles are independently reconstructed with dot products and compared as exact sets, and complete controls use a nonlinear layer quarter-turn phase floor(j/2) mod 4 at identical radii. The controls are not global optima. The exact finite palettes are primitive; every A-side pin is injective. The largest case n=896 has K=59488 versus same-radius phase control 59680; 49280 distinct actual off-support labels occur at two or more layer pairs. The off-support designation is relative to A's buffer bit and B's assigned support (not an additional prime divisibility type). The simple phase control often ties; it is not claimed that the coupled choice is optimal. The finite examples have finite weighted masses only. The principal achievement is an exact disjoint valuation palette decomposition, genuine off-support label transport and a proof that uniform rotation-ladder replication cannot solve the root unless a base pair already achieves a root-scale improvement. The new Lean declarations are algebraic interfaces, not a formalization of all three sections. Separate same-worker review/replay is not external independent review.
