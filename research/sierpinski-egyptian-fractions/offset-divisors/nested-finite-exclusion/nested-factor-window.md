# A finite linear window for the universal divisor hypothesis

Write p for the registered denominator. A violation of the first alternative gives positive s,d,q,v with sp+1=dq and d+1=5sv. Then q+1=sF and p+F=5qv for a positive F. Conversely these two equations give d=5sv−1 and the same original violation. In particular every F,q>0 with F|q+1 and 5q|p+F produces an explicit witness, even for composite q. When p≡1 mod5 the offset F is 4 mod5, hence F≥4. Since p+5v=Fd, while 5v≤d+1, every first witness satisfies 3d≤p+1.

The second alternative is equivalent to p(s+q)+1=5qsv with positive q,s,v. Its quadratic factorization is (5vs−p)(5vq−p)=p²+5v. Interchange the two factors to arrange s≤q. The corresponding new witness d=5sv−p is positive; from q(5sv)=ps+pq+1≤2pq+1 one gets 5sv≤2p+1. Thus 5s≤2p+1 and d≤p+1.

Consequently the universally quantified public premise for p≡1 mod5 holds exactly when it holds for 0<s,d with 5s≤2p+1 and d≤p+1. The original unbounded parameters in the premise can always be replaced by this finite window. The Lean source formalizes both directions, the complementary-divisor sieve, the quadratic identity, and the window equivalence.

The executable independently inspected every positive divisor of sp+1 for p=1 mod5 through 1001 and s≤2p+4: 1,882,669 pairs. It found 526 first and 1462 second witnesses. In 651 cases the original weighted witness fell outside the finite window and swapping actually moved it inside.
