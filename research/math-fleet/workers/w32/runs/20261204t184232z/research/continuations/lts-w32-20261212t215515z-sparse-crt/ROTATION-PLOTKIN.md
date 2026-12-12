# Complementary private-block rotations: weighted Plotkin obstruction and all-tag fibers

Research only. The balanced root is NOT solved.

## Model and exact labels

Let P,T be coprime products of powers of distinct odd split primes and Q=PT. At every prime power p^e dividing P choose either Gaussian factor pi^e or its conjugate, giving a product g_A of norm P; set alpha=g_A^2. Similarly g_B has norm T and beta=g_B^2. Take actual rational planar points a=alpha*x/P and b=beta*y/T for nonzero Gaussian integer bases x,y satisfying gcd(N(x)N(y),Q)=1. Arbitrary masks and repetitions of a tag are permitted, provided actual points are distinct. Reduced Gaussian denominator orientations distinguish distinct tags; the two colors are disjoint because their nonempty denominator supports are disjoint.

The entire squared-distance palette is exactly the set of L/Q, where
L=Q(N(x)+N(y))-2 Re(alpha*x*conj(beta*y)).
At each p|Q, w=alpha*x*conj(beta*y) is divisible by precisely one of the two oriented Gaussian prime factors (indeed by its 2e power), while the other is a unit modulo that prime. Thus w+conj(w) is a unit modulo either prime above p, and gcd(L,Q)=1. Every mixed edge therefore has the same reduced rational denominator Q. Denominator-support counting alone does not see these configurations.

## Weighted actual-fiber obstruction

Fix an A pin and distinct B targets b,c attaining the same actual distance. Set Z=conj(beta*y-beta'*y'), w=alpha*x*Z, and let S be the product of p^e over the equal target-tag bits, D=T/S. Equality gives
w+conj(w)=Q(N(y)-N(y')).
At each p|P the oriented factor of g_A divides w, and the opposite factor divides the trace, hence the opposite factor divides w as well. It is coprime to alpha*x, so it divides Z. At each p|S the factor of conj(g_B) in the common orientation divides Z to exponent 2e. Its opposite divides the trace, hence w, and cancels alpha*x. Therefore
P*S^3 | N(Z).
The factors are mutually coprime by distinct rational primes and opposite orientations. Since Z is nonzero, P*S^3 <= N(Z) <= 4 R_B^2 T^2, where R_B bounds base radii. Equivalently Q <= 4 R_B^2 D^3.

For m distinct actual targets in one pinned fiber multiply these inequalities over unordered pairs. Each binary tag bit differs in k(m-k) <= floor(m^2/4) pairs, even if tags repeat. Thus
Q^(m(m-1)/2) <= (4 R_B^2)^(m(m-1)/2) T^(3 floor(m^2/4)).
In particular P^5 > (4 R_B^2)^5 T^4 excludes any five-point fiber, giving K >= |B|/4. The same bound applies with P,T swapped. For comparable P >= T and R_B^2 <= T^(1/5-delta) this holds eventually for fixed delta>0. More generally d=log(Q/(4 R_B^2))/3 > log(T)/2 gives m <= 2d/(2d-log(T)) by dropping the floor. These are necessary actual-collision inequalities, not upper-envelope counts of the palette. They do not cover large-base or nonclean masks.

## Arbitrarily many distinct tags in one actual fiber

For squarefree P,T, fix a unit pin a=alpha/P with x=1. For any finite collection of distinct target tags beta_t=g_Bt^2 define g_t=g_A*g_Bt, h_t=P*beta_t/g_t and s_t=T*alpha/g_t. These are Gaussian integers; N(g_t)=N(h_t)=Q. At every p|Q, h_t has one oriented prime to exponent 1, and s_t is a unit in that component (it has the opposite orientation).

For each t construct a norm-one residue r_t modulo Q^2. Use the two split evaluations at Hensel lifts of i=+r and -r modulo p^2. In the component where h_t vanishes mod p, prescribe r_t=s_t+p mod p^2; prescribe its multiplicative inverse in the other component. These evaluations are units and their product is 1. Then s_t-r_t is exactly divisible by the oriented prime of h_t, and is a unit at its opposite. The Chinese remainder theorem realizes the pair of evaluations (r_{t,+},1) at every p by an integral z_t, with z_t/conj(z_t)=r_t mod Q^2. Pick integral u congruent to (product conj(z_t))^(-1) modulo Q^2. Multiply u by 1+Q^2 or a sufficiently large positive integer congruent to 1 mod Q^2. Set
v_t=u*z_t*product_{s != t} conj(z_s).
All have the same norm L=N(u)*product N(z_s), coprime to Q, and v_t=r_t mod Q^2. Then y_t=(s_t-v_t)/h_t is a clean Gaussian integer, and Q(a-beta_t*y_t/T)=g_t*v_t gives actual squared distance L/Q. Distinct tags give distinct targets. At least ceil(m/2) distinct target radii occur, since the common distance circle centered at a != 0 meets each circle centered at zero in at most two points.

Construct the reverse family at the unit pin b=beta_0/T in the same way. Choose L>4Q and reverse label M>4Q, excluding both unit pins from their respective fibers. The two unions are disjoint colors of size n=m+1, with an actual fiber of size m at each center. Arbitrary disjoint separated split-prime blocks are allowed; with both ranks >= g choose m=2^g tags by repeating bits over the other primes. Every prime then has both orientations, so none divides all mixed differences as a Gaussian factor (each p has differing orientations among the target or pin tags). Arbitrarily large log-weighted prime mass is available by the divergence of sum_{p=1 mod 4} log(p)/p; the finite experiments only use small blocks.

This construction does not ensure subperiod physical radii: the product of CRT factors is enormous. Furthermore any noncenter pin sees at least (n-1)/2 distinct distances to the opposite circle. Hence the family cannot solve the balanced root by amplifying its large selected fibers.

## Review and experiment distinctions

The proof uses actual equal distances, not sufficient residue conditions. The all-tag construction explicitly lifts all desired residues with a common norm. It is a positive construction but not a complete-palette asymptotic gain. The exact complete mixed palettes in the six tested all-tag examples are 7,19,67,259,1027,4099 for n=3,5,9,17,33,65; in these examples K=(n-1)^2+3, not a theorem for all choices. The selected fibers are 2,4,8,16,32,64. The scaled squared radii divided by Q^4 are enormous, so these examples are not genuinely subperiod. Same-worker mathematical review and separate exact arithmetic implementation are not external review.
