# A two-ray restriction at even Rule 30 records

Let C(n) be the origin bit at time n in singleton Rule 30 on the line, and R(n) the corresponding marked bit on the n-site ring. Write A(m) for C(2m)=R(2m), with m positive. If b_j(t) is the singleton bit at site t−j, then A(m) requires b_(2i+1)(m+i)=0 for every 0≤i<m. These tests describe the true first-wrap equality.

At lag P=2^r, let e be the least right-front index with b_e(P)≠b_e(0). At every temporal phase, column e complements across lag P and all earlier columns agree across that lag. For an even record e=2i and a fixed nonnegative separation d, put t=m+i and take parities in the following two length-d windows.

* Q(m) is the parity of b_e(s) OR b_(e−1)(s) for t≤s<t+d.
* H(m) is the parity of the white cells in column e−1 in the same window.

The actual update of column e+1 gives Q(m)=b_(e+1)(t) XOR b_(e+1)(t+d). Consequently A(m) and A(m+d) imply Q(m)=0 when m>i. The record flip gives the second identity Q(m+P)=Q(m) XOR H(m), since complementing a bit in an OR changes the output exactly when the other input is white. H(m+P)=H(m) depends only on the old phase. In particular if A holds at all four half-sizes m, m+d, m+P, m+P+d, then H(m)=0. PairedRecords.lean proves these identities and their implication for the genuine ring. 

For the cumulative count, an odd record is always active, with its tested bit as the gate. An even record is active exactly when H(m)=1, with Q(m) as its gate. The two lifts of an old phase have the same activity. Their gates differ exactly when active. Start each phase with weight one. A zero gate doubles its phase's weight at an active observation, and a one gate sets it to zero. An inactive observation preserves the weight. The two child weights sum to twice the old weight. Thus the total at rank r is exactly 2^r, and at most 2^(r−h) of its phases can clear h active tests, for 0≤h≤r. On m in [2^r,2^(r+1)), each true pair A(m), A(m+d) clears all its active gates. Activity can vary by phase and by lag. This supplies finite constraints even if all future record indices were even. It gives no unconditional lower bound on the number of active tests seen by true pairs.

A purely local prohibition on recurrent parallel white rays cannot justify such a lower bound. On an eight-site ring, the west-moving update u'_j=u_(j−2) XOR (u_(j−1) OR u_j) has a five-tick cycle through mask 0x1c with a permanently white residue. Tiling that ring gives protected parallels at arbitrarily large power-of-two separations. This example concerns a spatially periodic orbit with a different initial row. The single-seed origin frequency remains open.
