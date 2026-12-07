# First wrap of the singleton orbit

Let C(n) be the color of the origin at time n on the infinite line, with one initial black cell at zero. Let R(n) be the same observation for a circumference-n labeled ring with one initial black cell at zero. In both cases black is one. All observations before time n agree because the other copies of the seed lie outside the backward light cone.

At time n lift the ring to the line. The two initial rows differ at the endpoints −n and n of the cone. In an intermediate row add just the black cell at n. Flipping the remaining −n always flips the apex because the left input of Rule 30 is XORed with the other term. The flip at n passes the next inward gate at time t precisely when the unchanged middle input at (t,n−1−t) is white. Induction down the sole boundary path gives

C(n)=R(n) if and only if x(t,n−1−t)=0 for every 0≤t<n.

If n=2m+1, the rightmost ballistic black at (m,m) rules out agreement. If n=2m, write b_j(t)=x(t,t−j), extended by zero for j<0. The equality criterion requires b_(2i+1)(m+i)=0 for 0≤i<m. Before m the ray lies outside the support. The right-front recurrence is b_j(t+1)=b_j(t) XOR (b_(j−1)(t) OR b_(j−2)(t)); b_0(0)=1 and the remaining initial bits vanish. Thus the first 2K+2 columns form a closed finite dynamical system.

With K=26 the initial 54-column state first returns after P=2^21 ticks. In one period precisely m=0,4 pass all 27 diagonal tests. For m≤26 the physical direct calculation finds only n=8 equal. For all n≥1 this gives the uniform implication C(n)=R(n) only if n is 0 or 8 modulo 4,194,304. With K=27 the 56-column period is 8,388,608 and the surviving m are 0,4,6,291,456,6,291,460. The natural upper density of all possible C(n)=R(n) is thus at most 1/4,194,304. Within the listed residue classes the tests are necessary; equality for every n in them has not been established.

In particular the absolute value of the sum of C(n)+R(n)−1 for 1≤n≤N is bounded by four times ceil(N/16,777,216). Consequently any subsequential Cesàro mean of the true center is within 1/4,194,304 of the complement of a subsequential mean of the finite-ring diagonal along the same subsequence. This gives no proof that either sequence has a limiting mean or that it equals one half.

The executable checks the exact full-width return and all surviving phases by updating each spatial word once. An independent temporal-column implementation constructs a whole period of each column by binary doubling of cumulative XOR, checks its wrap bit against the initial value, rotates each column by its test age and intersects the masks. The two computations agree at all three reported widths. An independent direct single-seed line and cyclic simulator also checks 1,125,750 earlier observations and 1,500 apexes. The large finite screens are executable certificates; native Lean proof of their full semantics and evaluation is a separate gate.
