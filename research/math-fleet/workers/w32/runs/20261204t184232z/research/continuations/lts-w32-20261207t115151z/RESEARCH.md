# Multilevel folded checkerboards: exact multiblock realization and collision obstruction

Research-only, exact root Erdos661.erdos_661 remains open. Let m,r be even integers at least 4, n=mr/2, and set
P(j,k)=(j,h_j+c k), 0<=j<m, 0<=k<r, c>0.
Color by parity of j+k. These are 2n distinct points. This allows m independent vertical heights, rather than two-height or fixed conic folds.

## Exact labels and maximal generic palette
Same-column mixed distances have squared values c²t² for positive odd t<r, hence r/2 labels. For j>l, the complete squared palette is the union of
D(j,l,t)=(j-l)²+(h_j-h_l+c t)², 1-r<=t<=r-1, j-l+t odd.
Every t in this range occurs: choose k=max(t,0), u=max(-t,0). The parity condition ensures opposite colors; orientation is irrelevant. Distinct j>l give m²/4 opposite-parity pairs with r-1 even t, and m(m-2)/4 same-parity pairs with r odd t. The maximal possible actual count is therefore
L=r/2+(m²/4)(r-1)+(m(m-2)/4)r.
For fixed c>0 and previous heights, each new label for a new column j is a monic quadratic in h_j. Two such polynomials are identical only if their linear terms agree and their horizontal constants agree, implying l=l' and t=t'. Each new polynomial versus a previous constant is nonconstant. Thus at most L(L-1) real parameter values are forbidden at each stage (count each pair at most two roots). Any arithmetic progression of L(L-1)+1 distinct candidate heights contains a choice avoiding all unwanted equalities. Inductively all L labels can be realized distinctly.

## Triangular CRT construction with complete mixed coverage
Choose B separated sufficiently large dyadic blocks of primes p=1 mod 4. In each block reserve one prime for c; assign a distinct remaining prime to each off-column label (j,l,t). Extra primes can be assigned to any of those labels. Let C be the product of reserved primes; let Q_j be the product of all primes assigned to labels whose larger column is j (1<=j<m). The full period is M=C*product_j Q_j. Take c=C, h_0=0. At each stage j the preceding heights are already fixed. For each assigned p impose
h_j = h_l-c t+i_p(j-l) (mod p), i_p²=-1 mod p.
This guarantees p divides D(j,l,t). CRT gives a full residue class modulo Q_j. In stage 1 also impose h_1=0 mod C (coprime moduli), hence modulus C Q_1. Choose h_j in its residue class avoiding the finitely many roots above by testing at most L(L-1)+1 consecutive nonnegative lifts. This realizes exactly L actual squared values. Same-column labels are covered by the reserved prime in every block; all off-column labels receive a prime in every block. In particular all mixed pairs, not just special pairs, are covered.

Primitivity: the actual palette contains c² (same column with t=1) and 1+h_1² (adjacent columns 1 and 0 with t=0). Because h_1 is divisible by c, these two values have gcd one. No common scaling is hidden.

Physical height: h_1 < (L(L-1)+1) C Q_1, and h_j < (L(L-1)+1) Q_j for j>=2; max coordinate <= m+c(r-1)+max h_j. Thus max coordinate/M tends to zero for fixed m,r as all selected block primes grow, since each Q_j contains at least one prime from each block and m>=4. It can be made arbitrarily small for growing m,r by selecting blocks sufficiently far out; this is relative CRT sparsity, not small absolute diameter. Use all split primes in each block, assigning excess cyclically. For fixed m,r the prime number theorem in the progression 1 mod 4 guarantees enough primes in each sufficiently large dyadic block, and the sum(log p/p) tends to log(2)/2 per such block. Hence one can choose any number of widely separated blocks with growing total weighted prime mass. The actual palette is nevertheless of order m*n, so generic multilevel freedom is counterproductive. This is an existence construction, not a solution and not a claim of historical novelty.

## Genuine collision constraint for arbitrary real multilevel heights
More generally allow arbitrary distinct horizontal coordinates x_j and a common vertical spacing c>0. Fix a pin in column p, normalize by c, and write v_j=(h_j-h_p)/c (the pin row shift is an integer), X_j=(x_j-x_p)/c. Squared distances to opposite points in column j are X_j²+(v_j+t)² for r/2 distinct integer t. If v_j is irrational, these r/2 values are distinct: equality at distinct t,u forces 2v_j=-(t+u).
If the two classes v_j and v_l in the Q-vector space R/Q are linearly independent, the two column palettes intersect in at most one value. Indeed two different intersections have distinct t,t' and u,u' by injectivity; subtracting the equalities gives
2(t-t')v_j-2(u-u')v_l = (u²-u'²)-(t²-t'²) in Q,
contradicting independence. The horizontal constants cancel and need not be rational. Thus if s opposite columns have nonzero pairwise nonproportional classes, their actual pinned union has size at least
s*r/2 - binom(s,2)
and also at least (s*r/2)² / (s*r/2 + s(s-1)).
The first follows by counting each union element with multiplicity k and using k-binomial(k,2)<=1. The second follows from Cauchy-Schwarz on multiplicities, since sum k²=sum k+2sum binomial(k,2) <= s*r/2+s(s-1). If s>=delta*m and r>=eta*m with positive fixed delta,eta, the second bound is a positive constant times n: its ratio to n equals (s/m)*(r/2)/(r/2+s-1)>=delta*eta/(eta+2). This excludes a growing family of genuinely irrational multiheight folds when there are linearly many distinct rational directions at one pin and comparable or taller row counts. No bound on all rational-height cases or all aspect ratios is claimed.

## Modular analogue for rational heights
Take integer heights, odd integer c, and a pin in column p. For column j write w_j=h_j-h_p. If c does not divide w_j then the squared pin palette is injective in the integer row offset (because equality would give c|2w_j and c is odd). If two such columns share two actual values, subtraction of the two equalities gives
w_j(t-t') = w_l(u-u') mod c,
with both differences nonzero of absolute value <=r-1. Thus a short-relation-free selection of s columns obeys exactly the same two union lower bounds. This is an actual-distance bound conditional on the modular slope test, not a residue-envelope count. The CRT construction above does not need or assert this test.
