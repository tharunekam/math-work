# A gap in every cyclic Ruzsa ruler

Let p≥5 be prime, m=p−1, M=pm, and g a primitive root mod p. Define the cyclic Ruzsa set
A={t mod M : t mod p = g^(t mod m)}. Its m points have distinct nonzero ordered
differences. Indeed, a nonzero difference fixes the first coordinate exponent
difference d. Necessarily d≠0 mod m, and the difference of the second coordinates
uniquely gives the starting value via division by g^d−1. Thus any rotated copy of
A restricted to an integer interval is an ordinary Sidon set (including doubled sums).

**Theorem.** Some interval of 2p consecutive positions in Z/MZ is disjoint from A.
Consequently the maximum Sidon size in {1,…,p(p−3)} is at least p−1. At p=5 both
primitive roots produce a longest empty interval of exactly ten positions.

A window starting at t is encoded by u=t mod p and c=g^(t mod m) in Fp×. These
parameters are independent by the Chinese remainder theorem. A window of length
2m is empty precisely when
P(u,c)=product_{j=0,…,2m−1}(u+j−c g^j)
is nonzero. One may sum over all c in Fp since every P(u,0) is zero.

Write S0=sum_{u,c}P and S1=sum_{u,c}uP. For any polynomial of total degree
at most 2m+1, its sum over the field square equals the coefficient of u^m c^m.
Indeed a one-variable power sum is −1 for positive multiples of m and zero
otherwise, including exponent 0, and 3m>2m+1. In degree 2m the homogeneous
part of P is H=(u^m−c^m)^2, giving S0=−2. In degree 2m−1 the contribution
from positions k and k+m, for 0≤k<m, is
(2k−1) H/(u−g^k c). The coefficient of u^(m−1) c^m in each quotient is −1:
expand H/(u−ac)=(u^m−c^m)sum_{j=0,…,m−1}u^(m−1−j)(ac)^j.
Thus S1=−sum_{k=0,…,m−1}(2k−1)=−m(m−2)=−3 in Fp.

Assume no longer empty window exists. Both neighbors of every empty
2m-window must be occupied, so u−1=c/g and u−2=c. These determine the
unique possibility c=g/(1−g), u=2+c. Since S0≠0, the support is nonempty,
and if supported at this unique point we must have u=S1/S0=3/2. This forces
g=−1, a contradiction because p≥5. Hence there exists an empty window of
2m+1=2p−1 positions. A maximal gap cannot have this exact size: its occupied
endpoints would be 2p apart, equal modulo p and distinct modulo p−1. The graph
of the injective map i↦g^i has no such pair. Enlarge to obtain 2p empty positions.

After rotation, the complementary interval of M−2p consecutive positions
contains all m points. Translation gives an ordinary Sidon subset of
{1,…,M−2p}. Writing k=p−1, this is h(k²−k−2)≥k. Positions count the
two occupied endpoints in the complementary interval exactly once.

The cyclic construction is classical (Ruzsa). This is an ordinary finite-field
proof of a prime-indexed lower bound. The full Erdős 30 root concerns every
integer and every positive exponent.
