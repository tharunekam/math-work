# Circumcircle divisor bound for actual confined label fibers (research only)

Input: generation 80 parity-sharpened label-fiber confinement, pinned at 7a352dff8cc0407454c482694781cbb0f9191c58. Let q be odd squarefree split, q|N(a), q|N(b) for every opposing point, k an actual label, Z=gcd(q,Re(a),Im(a)), e=q/gcd(q,k), D the opposing diameter. The label fiber is contained in a translate of an ideal of norm L=2qe/Z. Let Y=D²/L. Translate by one fiber point and divide by an ideal generator. The normalized fiber consists of distinct integer points on one circle, of squared diameter <=Y.

## Radius-free arithmetic theorem
For any r>=3 distinct integer points on one circle, choose three points, translate one to 0 and call the other two u=(u1,u2), v=(v1,v2). Write A=N(u), B=N(v), C=N(u-v), delta=u1*v2-u2*v1, w=(A*v2-B*u2, u1*B-v1*A). Noncollinearity follows because a line meets a circle in at most two distinct points. Thus delta !=0. The circle equation is 2c·x=N(x) for center c, so Cramer's rule gives w=2delta*c. Direct expansion gives
    w·x = delta*N(x) for every point x,
    N(w)=A*B*C.
Hence the injective map x -> 2delta*x-w sends the entire fiber to integer solutions of N(y)=A*B*C. If g=gcd(2delta,w1,w2) (positive), divide by g to obtain the stronger bound
    r <= r2(A*B*C/g²) <= 4*tau(A*B*C/g²) <= 4*tau(A*B*C).
The first representation bound follows from unique factorization in Gaussian integers, or the sum-of-two-squares formula. Here r2 counts ordered signed pairs and tau counts positive divisors. There is no dependence on the original circle center or radius. Every A,B,C<=Y, so the argument of tau is <=Y³. This is stronger asymptotically than the previous cubic perimeter bound; the two bounds may both be used.

Moreover, cyclically order the normalized points on the circle; perimeter P<=4sqrt(Y) by total coordinate variation. Some two consecutive edges have combined length <=2P/r<=8sqrt(Y)/r by averaging. Take their three endpoints as the triangle. All three chords are then <=8sqrt(Y)/r, so the integer N=A*B*C/g² is <=(64Y/r²)^3. This is an additional self-consistent, center-free bound. There is no assertion that all triangles attain that bound.

## Logarithmic threshold consequence
Wigert's classical upper bound says max_{m<=M} log tau(m) <= (log 2+o(1))*log M/log log M. For completeness the upper bound follows by splitting primes at (log M)^alpha for 0<alpha<1: at most (log M)^alpha small primes contribute O((log M)^alpha log log M); for each larger prime power p^a, log(a+1)<=a log 2, and sum of those exponents <=log M/(alpha log log M). Let alpha approach 1. Consequently uniformly over Y large,
    log(max(2,r)) <= (3 log 2+o(1))*log Y/log log Y.
For any fixed 0<c<1/(6 log 2), put W(n)=exp(c log log n * log log log n) for sufficiently large n. When Y<=W(n), every actual fiber has r<= (log n)^(3c log 2+o(1)) or r<=2. This is o(sqrt(log n)). For a balanced root-witness palette K=o(n/sqrt(log n)), the number of opposing points in all such fibers is <=K*o(sqrt(log n))=o(n), uniformly at every pin. The same conclusion even holds for K=O(n/sqrt(log n)). In original variables, almost every mixed edge at every pin must have
    e < D² Z / (2q W(n)).
This is stronger than the prior fixed power log threshold because W grows faster than every fixed power of log n. This is still only a necessary condition inside the norm-congruence model, not a construction or general planar lower bound. Fixed proportion certificates must still save epsilon/H on the larger-side scale. For unequal cardinalities one uses the actual row length and bound K; no new asymptotic claim there.

The Lean interfaces below formalize polynomial identities and the injectivity of the integer scaling map, not Gaussian factorization, the circle geometry or maximal-order asymptotics. No new kernel verification or root claim. Historical novelty not asserted.
