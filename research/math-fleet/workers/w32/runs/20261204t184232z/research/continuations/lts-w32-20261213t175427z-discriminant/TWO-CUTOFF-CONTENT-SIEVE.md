# Two-cutoff sieve for sparse correlated masks with unbounded split content

Research only, generation 166. The long progression theorem assumed a step that is nonzero in at least one component of every split prime. This note removes that assumption for an important new correlated family: the long step may have arbitrarily many rational split factors, and the offset side may grow subpolynomially. It uses the ordinary fundamental lemma, large sieve and Gaussian UFD. No root proof.

## 1. Actual construction and statement

Let l>=h>=2, h even, a,b coprime positive integers of opposite parity, alpha=a+ib, beta=a-ib, P=N(alpha). For the finite point set

    W={2a(x+iy)+beta(e+if): 0<=x,y<l, 0<=e,f<h}

color by e+f mod 2. This is the image of the sparse correlated two-slot mask (z1,z2)=(x+iy,x+e+i(y+f)) under alpha z1+beta z2. With q=l+h-1, both slots fit the original q-box. If P>2(q-1)^2 then it is injective, since the original two-slot map has kernel (beta t,-alpha t) and gcd(alpha,beta)=1. The colors are disjoint and balanced, each n=l^2 h^2/2. Let N=2n. The full complete mixed distance words are exactly

    2a(d_x+i d_y)+beta(d_e+i d_f),
    |d_x|,|d_y|<l, |d_e|,|d_f|<h, d_e+d_f odd.

This is an attained difference set, not an upper envelope. It includes norm P and norm (3a)^2+b^2, using (d_x,d_y,d_e,d_f)=(0,0,1,0) and (1,0,1,0). Their gcd is gcd(P,8a^2)=1. Thus every split p|P participates in actual divisibility and nondivisibility, and the complete spectrum is primitive. The centered radius is <=sqrt(2P)(q-1)<P.

For fixed c,C>0, suppose all ambient squared distances are <=l^C. For ANY subsets A,B of the opposite parity colors, each of size >=cN, the following holds uniformly in a,b and the masks along every sequence l->infinity with h->infinity and h<=l:

    K >= k(c,C) N/sqrt(log l) >= k(c,C) N/sqrt(log N).

There is a corresponding bound for bounded h, with constants allowed to depend on an upper bound for h (Section 6). Consequently no sequence in this family at polynomial height can meet the balanced or fixed-positive-proportion little-o criterion: along a subsequence h is either bounded or tends to infinity.

The split content of 2a is unrestricted. In particular this includes h growing slower than every positive power of l, the regime not covered by applying the long progression theorem directly to beta and offset side h.

## 2. Separate prime groups and lower sieve on their product

Set D1=floor(sqrt(l)), D2=floor(sqrt(h)), Y_i=D_i^(1/s) for a fixed sufficiently large s. Choose p0 large and epsilon small depending on c. Split the sieving primes into disjoint groups

    M1: split p0<p<=Y1 with p not dividing a;
    M2: split p0<p<=Y2 with p dividing a.

Use products M_i also to denote their CRT periods. At each p choose one Gaussian prime pi_p above p. On M1 the rational step 2a is a unit; on M2 beta is a unit because gcd(a,b)=1. Normalize the two additive quotient maps by 2a and beta respectively. The first normalized residue of a point depends on x with coefficient 1. The second is independent of x,y and depends on e with coefficient 1.

Let F_i=1_{gcd(r_i,M_i)=1} on Z/M_iZ and F=F1 F2. For each i choose pointwise lower and upper beta-sieve functions L_i,U_i of level D_i with coefficients of absolute value <=1. On the uniform CRT group, write V_i=prod_{p|M_i}(1-1/p); the fundamental lemma gives (1-epsilon)V_i<=E L_i<=V_i<=E U_i<=(1+epsilon)V_i. These estimates are uniform in the choice of subfamily of split primes because sieve dimension at most 1 suffices. Empty groups use the function 1. The U_i are nonnegative everywhere.

The correct lower approximant to the product is

    G=L1 U2+U1 L2-U1 U2 <= F1 F2.

Indeed replacing each L_i by F_i can only increase the expression, and the resulting expression is F1 F2-(U1-F1)(U2-F2). The product L1 L2 alone would NOT be a valid lower bound. Put V=V1V2. Independence on the full CRT group gives E G >=(1-4epsilon)V: write E G=(E U1)(E U2)[1-(E U1-E L1)/(E U1)-(E U2-E L2)/(E U2)], and use the two relative differences <=2epsilon. Also G<=F pointwise.

The exact F has mean V and each nontrivial Fourier coefficient has absolute value <=V/(p0-1), by CRT and the local coefficients of 1_{r!=0 mod p}. The nonnegative F-G has mean <=4epsilon V. Thus the lower approximant G has nonzero-frequency coefficients bounded by V(4epsilon+1/(p0-1)). Its support is contained in the product of rational frequency sets of reduced denominators <=D1 and <=D2. The latter sets are each 1/D_i^2-separated. Finally V>=prod_{split p<=Y1}(1-1/p) >> 1/sqrt(log l), since h<=l and the two prime sets are disjoint. Separately V_i >>1/sqrt(log side_i).

## 3. Anisotropic large sieve for arbitrary masks

For a mask U of the actual words, let S_U(theta1,theta2) be its exponential sum in the two normalized CRT quotients. After fixing y,f, the phase in x,e has the form

    theta1*x + (kappa(theta1)+theta2)*e + constant(theta1,theta2,y,f).

Here kappa(theta1) is the residue-frequency contribution of beta/(2a) in the first CRT group; it depends only on theta1. Use Cauchy-Schwarz across the l h choices of y,f. For fixed y,f and theta1, apply the ordinary 1D large sieve to the shifted set kappa(theta1)+theta2 in the e coordinate. Then sum over theta1 and apply the ordinary large sieve to the x coordinate for every e. This gives

    sum_{theta1,theta2 in supp G} |S_U|^2
      <= l h (l-1+D1^2)(h-1+D2^2)|U| <= 4 N |U|.

The shifts depending on theta1 do not change separation for the e-coordinate application. Fourier inversion, G<=F and Cauchy-Schwarz yield at least

    (1-4epsilon)V |A||B|
      -4 N V(4epsilon+1/(p0-1)) sqrt(|A||B|)

actual sifted mixed edges. Taking epsilon<=c/512, p0-1>=128/c makes this >=c^2 V N^2/2.

## 4. Remove high valuations at small primes and rational offset divisibility at large content primes

For upper bounds use U1 U2>=F. The elementary conditional estimate used repeatedly is the following. Fix all ordered-pair coordinates except the x coordinate of the first point. Because 2a is a unit at each p in M1, for a modulus d|M1 the divisibility test selects one residue class of x modulo d. With an additional prescribed residue of x modulo r coprime to M1, it selects one class modulo rd. Summing the upper weights yields

    sum_{x in [0,l), x=residue mod r} U1 <= (1+epsilon)V1*l/r + O(D1)

uniformly in the other coordinates; r=1 means no extra restriction. Similarly the e-coordinate sum of U2 in a residue modulo r coprime to M2 is <=(1+epsilon)V2*h/r+O(D2), since beta is a unit on M2. Importantly U2 is independent of x. The upper error is relative o(1) without the extra restriction, since D_i/side_i=o(V_i). For fixed extra r the same holds. These estimates apply on full ordered pairs, so may overcount same-color or equal points.

### Small split primes p<=p0

Choose a component pi above each such p, and remove sifted edges with v_pi(z)>=2J for a fixed integer J large in terms of c,p0, where z is the physical difference. Let k=v_p(a), the valuation of the rational coefficient 2a at pi. If k<J, fixing the other coordinates imposes either no solution or one residue of x modulo p^(2J-k), hence a subset of one residue modulo p^J. This follows by dividing the congruence by pi^k if the constant term is divisible by pi^k; the coefficient after division is a unit. Apply the x upper estimate first with r=p^J, then the unrestricted e estimate. If k>=J, the high valuation implies pi^J divides beta(d_e+i d_f) since the rational base term vanishes modulo pi^J. Here beta is a unit (p divides a). Fix f and the other variables; this restricts e to one residue modulo p^J. Apply the unrestricted x upper bound and then the e upper bound with r=p^J. In either case the number of bad sifted edges, upper bounded in the full pair space, is at most ((1+epsilon)^2/p^J+o(1)) V N^2, uniformly in k and p. The modulus p^J is fixed. Choose J so the sum over split p<=p0 is <=c^2/16 for all sufficiently large l,h. Only the chosen component's exponent is capped, not both.

### Large content primes p|a, p>Y2

For an actual mixed pair the offset difference d_e+i d_f is nonzero because d_e+d_f is odd. Remove sifted mixed edges for which a rational p|a with p>Y2 divides BOTH d_e and d_f. Such a p must be <=h-1, since the offset difference is nonzero. For each p, fix f' in the second word; the number of first f with f=f' mod p is at most h/p+1. Fixing f and all other coordinates except first x,e, sum U1 over x without extra restriction, and U2 over e=e' mod p with r=p (coprime to M2). The latter is <=(1+epsilon)V2*h/p+O(D2). Divide the resulting full-pair upper bound by V N^2. It is at most

    (1+epsilon+O(D1/(l V1))) *
    (1/p+1/h) * ((1+epsilon)/p+O(D2/(h V2))).

Summing over p in (Y2,h] gives o(1) as h->infinity, uniformly in a. For the main term use sum_{p>Y2}p^-2=O(1/Y2) and sum_{p<=h}1/p<=1+log h. For the error use D2/(h V2)=O(sqrt(log h)/sqrt(h)) and sum(1/p+1/h)=O(log h). This is a relative estimate on sifted edges, not an unweighted deletion. Thus for sufficiently large h,l at least c^2 V N^2/4 actual mixed edges survive both removals.

## 5. Actual norm fibers after the deletions

For a specified physical difference at most N mixed pairs realize it. The surviving edges therefore supply >=c^2 V N/4 different physical vectors. Fix an attained norm lambda<=l^C.

* For every split p<=p0 at most 2J allocations of v_p(lambda) between its Gaussian components are possible, since the chosen exponent is <2J.
* For p in M1 or M2, only one allocation is allowed.
* For split p not dividing a with p>Y1, the total exponent is <=log(lambda)/log(Y1)<=3sC. Their allocation product is <=2^ceil(3sC).
* For split p dividing a with p>Y2, the fact that p divides lambda implies p divides N(d_e+i d_f): modulo p the rational base term vanishes and beta is a unit. The number of distinct such p dividing a fixed label is at most log(2(h-1)^2)/log(Y2)<=9s for large h, by taking ANY one surviving witness of that label. At each of these p the removed rational-divisibility condition ensures at least one component of d_e+i d_f is a unit, hence at least one component of z is a unit. So the whole exponent of lambda at p is in just one of two orientations: at most two choices, regardless of its size. This is why simply bounding the total exponent of lambda at such p (which could grow with l) is not needed.

Inert and ramified factors are forced; four units. There are at most 4(2J)^#{split p<=p0}*2^ceil(3sC+9s) physical vectors per surviving label, an absolute constant for fixed c,C. Divide by this constant and use V>>1/sqrt(log l), proving the theorem.

## 6. Bounded offset side

If h<=H0 fixed, choose p0>=2(H0-1)^2 in addition to the spectral requirement and use ONLY M1 with the x long direction. Every omitted content prime p|a with p>p0 is absent from all actual mixed labels: the nonzero offset difference has norm <=2(H0-1)^2<p, and beta is a unit. The one-dimensional progression Fourier proof applies to M1, with V1>=the full split product. For p<=p0, let B0 be an integer upper bound on every valuation of a nonzero offset difference, e.g. ceil(log_2(2(H0-1)^2)). If k=v_p(a)>B0, then beta is a unit and the chosen valuation of z is <=B0 automatically. If k<=B0, the event v_pi(z)>=B0+J forces at most one x residue modulo p^J after fixing the other coordinates. Remove these sifted pairs using the x upper estimate; choose J sufficiently large. Every small split prime now has <=B0+J allocation choices. The remaining large primes not dividing a are controlled by the polynomial norm-height bound; the rest are absent. This gives the stated bound with constants depending on H0.

## 7. Actual infinite prime-block family and experiment

One can arrange unbounded split content in a and separately unbounded active selected split-prime mass in P. Pick a as a product of a growing list of split primes. Independently choose disjoint active split-prime blocks Q with arbitrarily separated supports and growing sum(log p/p); for each p|Q impose b=a*r_p mod p with r_p^2=-1 mod p. Impose b coprime to a (e.g. b=1 mod each prime dividing a) and even b (a odd). CRT gives arbitrarily large b, which can also be taken >=a. Then P=a^2+b^2 is odd, gcd(a,b)=1, and Q|P. The construction does not require P squarefree. Choose q even near P^(1/3) and h even with h<=q/2, put l=q-h+1. Norm height is polynomial in l, R/P=O(P^-1/6), all prescribed active primes divide the attained label P and none divides (3a)^2+b^2, and the palette is primitive. Choosing h=o(q) makes the mask sparse in the former q^4 ambient box. The theorem proves this promising-looking family cannot beat the root scale even with arbitrary fixed-density submasks of this new sparse ambient set.

The executed coupled.py and coupled.js test 36 actual configurations with two choices of a (unit or growing split content), q=8,12,16,24,32,48 and h=2,4,6. They exhaust all 2,235,936 attained odd difference words per implementation and independently directly enumerate 2,664,480 complete mixed pairs per implementation in the smaller cases. All configurations are primitive and subperiod. All reported labels include cross-offset mixed pairs. The same-cardinality compact grid control is better in every case; neither selected orientation nor a finite reduction proves the root. Parameter choices not optimized; finite a has only up to two split content primes. No finite experiment is asserted to establish the asymptotic theorem.

## Review and limitations

The two sieve cutoffs are necessary: applying a single long-coordinate sieve to content primes would be invalid, and applying a single short-coordinate cutoff to every prime would lose the target scale. The pointwise lower product is constructed with U_i>=0, not by multiplying signed lower bounds. The spectral approximation is on the uniform CRT product, not on the actual mask; the actual masks enter only through anisotropic large sieve. Upper weights are applied sequentially, with U2 independent of x; this avoids a spurious product of sieve levels in the short-side error. Bad rational offset primes are removed relative to the sifted edge count, and the remaining big content primes are counted by the offset norm, not by the huge physical norm. The proof relies on parity to exclude zero offset differences. General arbitrary correlated masks without a box of independent offset directions, superpolynomial height, and vanishing density within the sparse ambient set remain open. Same-worker proof review and separate exact-language replay, not an external reviewer. Full analytic proof remains ordinary, not Lean formalized.
