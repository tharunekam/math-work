# Exact duplicate deletion correction, optimal alternating rank-five masses, and two-root periodic gain

W67 generation 7, independent lower strand. These are mathematical bounds in the fixed cyclic construction, not Lean verdicts or exact root values.

Use the rootwise early/late edit theorem in cyclic-rootwise-early-late.md. Let m=r-1 and q=k-1, and use normalized nonnegative masses x with sum q. Its proof already permits every choice of J (early roots) and L subset J (late roots).

## 1. Rank-four simplex: count symmetric deletions once

For m=3,q=4, a late deletion at root j is the same occupancy (2,2) as the late deletion at root j+2. No other edit duplicates a deletion, since a heavy (3,1) root is unique and the opposite unordered pair has only these two representatives. The exact edited missing ordered-word polynomial for arbitrary J,L is therefore

P_edit = P - 4 sum_{j in J} x_j^3 (x_{j+1}-x_{j+3})
           - 4 sum_{j in L} x_j^3 x_{j+2}
           + 6 sum_{j=0,1 : j in L or j+2 in L} x_j^2 x_{j+2}^2.

This corrects the deliberately conservative double charge of the preceding theorem. The positive-cut proof of clique-freeness is unchanged, because a repeated deletion is still present in the deletion family. Take all four roots in both J and L, with masses all one. The unedited missing polynomial is 108, the early net gain zero, late insertions contribute 16, and the two distinct late deletions cost 12. Hence P_edit=104 and

d(5,4) >= 1-104/4^4 = 19/32.

This improves the earlier 2448407/4194304. In balanced physical fibres of L vertices the exact net increase over the unedited graph is
4*choose(L,3)*L - 2*choose(L,2)^2 = L^2*(L-1)*(L-5)/6,
positive for L>5. The limit follows by dividing the physical count by choose(4L,4). No global optimality claim.

## 2. Exact optimization of rank-five alternating rootwise edits

For m=4 and even q>=6, choose alternating masses a,b with a+b=2 and a>=b>=0. The classical missing polynomial is q*256 by the prior periodic window identity. Early gains at the two roots are a^4*b and b^4*a, so select both. The late gain at the larger root is a^4*b-2*a^3*b^2, positive precisely when a>2b and b>0; the smaller root cannot have positive late gain. No symmetric deletion duplicates occur for m=4. Put t=b/a in [0,1], a=2/(1+t). The exact gain coefficient relative to 256, after division by q, is

G(t)=80*(t+t^4+max(0,t-2*t^2))/(1+t)^5.

This is the best root selection for these alternating masses, by the independent additive gain formula. For 0<=t<=1/2 the sign of the derivative is the sign of
H(t)=2-12*t+6*t^2+4*t^3-t^4.
H'(t)=-12+12*t+12*t^2-4*t^3 <= -3 throughout this interval. H(0)>0 and H(1/2)<0. Thus exactly one root tau lies in (0,1/2); G strictly increases before tau and decreases after tau on this interval. For 1/2<=t<=1 the derivative numerator is (1-t^2)*(t^2-4*t+1), which is negative on [1/2,1), since t^2-4*t+1 decreases there and is already negative at 1/2. Continuity gives a unique global maximum at tau (up to swapping the alternating phases).

Consequently for every odd k>5 the alternating family achieves the constructive bound
d(k,5) >= 1-[256-80*(2*tau-2*tau^2+tau^4)/(1+tau)^5]/(k-1)^4,
where tau is uniquely specified by H(tau)=0 and 0.186<tau<0.187.
Real masses follow from rational approximation by finite fibre sizes, with the polynomial continuous. A convenient rational witness is a=27/16,b=5/16, giving G=21735675/2097152, and thus

d(k,5) >= 1-515135237/(2097152*(k-1)^4).

The coefficient is strictly smaller than 39797/162 from the earlier (5/3,1/3) assignment. For k=7 this gives 2202773755/2717908992. The algebraic formula is optimal in this particular alternating rootwise family, not among all admissible hypergraphs or arbitrary mass profiles.

## 3. Two-root strict improvement in odd ranks r=2h+1, h>=3

Suppose h divides q and m=2h (so q>=3h). Let a=2h^2/(2h+1), b=h/(2h+1), and take an h-periodic profile with masses a at residue 0, b at residue d, zero elsewhere, where d=1 if h=3 and d=2 if h>=4. The periodic window identity gives P=q*m^m. For any nonzero root j, its early gain is x_j^m*(m-2*x_j-x_{j-1}), since the m consecutive masses total m and the offset m mass equals x_j. Select both roots for early edits and no late roots. At the a root the predecessor is zero. At the b root the predecessor is a when h=3, and zero otherwise. Using a+b=h and m=2h, the two gains sum to

a^m*(m-2*a) + c*a*b^m,  c=1 if h=3, c=2 if h>=4.

Both are positive. It follows that
d(k,r) >= 1-[m^m-(m+1)/h*(a^m*(m-2*a)+c*a*b^m)]/q^m.

The extra positive coefficient (m+1)*c*a*b^m/h strictly improves the preceding single-root periodic formula for this divisor h. Other divisors and constructions can dominate. This supplies an infinite all-rank construction subfamily; it makes no literature-best claim.

The companion replay independently enumerates complete simplex occupancies for all 3^4 root masks, directly counts ordered words for four mass profiles per mask, checks alternating integer weights and sparse two-root periodic profiles, and verifies the strict arithmetic comparisons. It does not run Lean.
