# Composite-order prime-power selector and hybrid local lower tail

Generation 11. Ordinary mathematical result for the exact Sun target; no full proof or new Lean acceptance. Work on the physical rectangle, admissible shapes, primitive phase r mod 8 and positive offsets s=u*9^b+v*25^d from bilinear-pointwise.md. Write B,D comparable to log X, K the total number of physical cells, ell=log log X and T=ell/12. All constants below are independent of the input n in [X,2X).

## 1. A genuinely larger deterministic selector

For each odd prime q<=T, define a set of orders J_q. For q<101 use J_q={q}. For q>=101 put

    R_q=max(1,floor(sqrt(log(2q+1)/(8 log 9)))),
    J_q={q^a r: a=1 or 2, 1<=r<=R_q, r odd}.

Here R_q<q. Define S_*(T) to be the inert primes p>3 with ord_p(9) in the union of the J_q. Each order has unique largest prime q and q-adic valuation a; hence the groups are disjoint. The set contains the whole generation-10 prime-order selector, prime-square orders q^2 for all q>=101 up to T, and growing families of mixed composite orders. We prove the following two claims:

(i) On EVERY admissible shape and at every n, at least c BD exp(-C T/log T) cells have v_3(n-s) in {0,2} and p not dividing n-s for ALL p in S_*(T). This is a deterministic local theorem, not conditional on an initially soluble exponent cell.

(ii) Fix any 0<gamma<3, put y=ell^gamma. The exact finite-conductor support sum U_W is >=K exp(-o(ell)) uniformly on all primitive classes if W includes 8, arbitrary precision e3>=3 at 3 and e_p>=1 at all S_*(T), and squarefree precision at other inert primes <=y, provided log W=o(log X). Extra split primes do not affect U_W. The actual conditional support-count mean is consequently >=c_delta (log X)^(3/2-delta) for each fixed delta>0.

First, select d in one class mod 9 and take b>=2, exactly as in generation 10: if n=1 mod 3 select v*25^d=n-9 mod 27, otherwise any fixed class mod 9. This ensures v_3(n-s)=2 or 0 respectively, for every b>=2. There are D'>=D/18 such d eventually.

For an order h=q^a r denote the number of inert primes having exactly this order by N_h. All divide 9^h-1. As h divides (p-1)/2, p>=2q+1. Thus

    N_h log(2q+1) <= h log 9.

At q<101 the single order q has N_q<q, using the explicit factorization 9^3-1=8*7*13 at q=3 and log(2q+1)>log 9 for q>=5.

For large q the total conditional proportion we will forbid in its q-power block is at most

    sum_{h=q^a r in J_q} N_h/q^a
      <= 2 log 9 * sum_{odd r<=R_q} r / log(2q+1)
      <= 2 log 9 * R_q^2 / log(2q+1) =: 1-rho_q.

For R_q=1 and q>=101 this is <=2 log 9/log 203<5/6. For R_q>=2 it is <=1/4. For small q define rho_3=2/3 and rho_q=1-log 9/log(2q+1) for q>=5. Hence all rho_q are bounded below by an absolute positive constant. Let rho=prod_{q<=T, q odd prime} rho_q. Chebyshev gives rho>=exp(-C T/log T)=exp(-o(ell)).

Let R=max_{q<=T} R_q (taking R_q=1 for small q). Form the exponent period L=lcm(prod_{3<=q<=T, q prime} q^2, lcm_{1<=r<=R, r odd} r). Every selected order divides L. The elementary bound theta(T)<=3T gives log L<=6T+R log R=(1/2+o(1))ell, so L=(log X)^(1/2+o(1)). Write L=prod q^{E_q}. All prime factors of a cofactor r in J_q are strictly smaller than q and its prime powers divide L.

Fix d from the allowed class. Expose the CRT blocks b mod q^{E_q} in INCREASING q. When a block q is exposed, all residues modulo the cofactors r in J_q are already fixed. A prime p of order q^a r can impose at most one bad residue b mod q^a: the equation u*9^b=n-v*25^d mod p has either no solution or a unique class modulo q^a r, and its r component is already fixed. In the block q^{E_q}, it excludes at most q^{E_q-a} values. The union bound and rho_q give at least rho_q q^{E_q} allowed block values for EVERY earlier choice. This proves no dead end, without assuming the masks are independent. Select uniformly among the allowed block values at each stage.

After all blocks are selected, lift their CRT residue uniformly into the consecutive interval [2,1+B'] with B'=L floor((B-1)/L), so B'>=B/2 eventually. Choose d uniformly in the selected class. The resulting probability measure mu has mass <=1/(D' B' rho) on each cell: each block contributes at most 1/(rho_q q^{E_q}), each lift contributes L/B'. Its support therefore has >=D'B' rho cells, all locally compatible at 3 and S_*. This proves (i).

The added prime-square orders are not a potentially empty extension. For every odd prime q=3 mod 4, set A=-3 and C_q=sum_{j=0}^{q-1} A^{qj}=Phi_{q^2}(-3)>0. Since A=1 mod 4, C_q=q=3 mod 4. It is odd and not divisible by 3. Also q does not divide C_q: modulo q the geometric sum equals (A^q-1)^{q-1}, nonzero since A^q=A=-3 mod q and q is odd. At least one prime p=3 mod 4 divides C_q. For this p, A^{q^2}=1 mod p by the geometric identity, but A^q is not 1 (otherwise p divides q). Thus ord_p(A)=q^2, and ord_p(9)=ord_p(A^2)=q^2 as q is odd. Infinitely many q=3 mod 4 give distinct such p, and for q>=101 all belong to the enlarged selector once T>=q. No factoring or density hypothesis is needed. The total log product of all selected primes is O(T^3 log(2T)), since summing h log 9 over q,a,r costs at most O(T^3 R^2). At bounded precisions the conductor budget holds automatically.

## 2. Projection estimate despite dependent masks

Let h be any positive integer with hL<=B', and g=gcd(h,L). For a fixed d and any prescribed residue b0 mod h, first consider the CRT residue t mod L. At a block q where q^k exactly divides g, the conditional probability of the prescribed congruence t=b0 mod q^k is <=q^(E_q-k)/(rho_q q^E_q)=q^(-k)/rho_q, regardless of all earlier choices. At blocks not dividing g no constraint is imposed. Iterated conditional expectations therefore give

    Pr(t=b0 mod g | d) <= F(h)/g,
    F(h)=prod_{q|h, 3<=q<=T, q prime} rho_q^(-1).

For each compatible t, the fraction of its B'/L lifts satisfying b=b0 mod h is at most g/h+L/B'. Hence

    Pr(b=b0 mod h | d) <= F(h)(1/h+L/(g B')) <= 2F(h)/h.

As rho_q are uniformly bounded away from zero, F(h)<=C_epsilon h^epsilon for every epsilon>0: absorb the finite small q into the constant and use rho_q^(-1)<=q^epsilon at the remaining primes. This is a divisibility-sensitive bound, not the much worse inverse of rho for all blocks.

Fix 0<theta<1/2 and z=(log X)^theta. The last bound holds uniformly for h<=z eventually. At any inert p>3 not selected and p<=z, write h=ord_p(9), j=ord_p(25), m=min(h,j). The d distribution mod j is bounded by 27/j as in generation 10, since d is in one mod-9 class and j<=z<=D. The generation-4 coset estimate bounds the fraction N/(hj) of colliding residue pairs by f=6m^(-4/3)+p^(-3/4), and for each d there is at most one b residue mod h that collides. (If n=0 mod p there are none.) Conditioning on d, then applying the d marginal, proves

    Pr_mu(p | n-s) <= C_epsilon h^epsilon min(1/h,f)
        <= C'_epsilon (m^(-a)+p^(-b0)),
    a=4(1-epsilon)/3, b0=3(1-epsilon)/4, 0<epsilon<1.

For the middle inequality split h at 1/f; use (x+y)^(1-epsilon)<=x^(1-epsilon)+y^(1-epsilon). This bound is valid despite dependence of the CRT masks on d and earlier blocks.

For y=ell^gamma choose epsilon small enough that gamma(1-a/2)<1. The grouped-order budget sum_{m_p=k} log p<=k log 225 and Chebyshev, splitting at sqrt(y), give

    sum_{p<=y, p inert, p>3} log(p+1)*(m_p^(-a)+p^(-b0))
       = O_epsilon(y^(1-a/2)) = o(ell).

Indeed the small-order part is bounded by sum_{k<=sqrt(y)} k^(1-a), the large-order part by y^(-a/2) theta(y), and the p term by partial summation, with b0>=a/2. The selected-cell measure's expected squarefree log penalty at unselected primes <=y is thus o(ell), uniformly in alpha. At 3 and selected primes the weights are >=1 at arbitrary precision. At a remaining squarefree inert prime the weight is >=exp(-log(p+1)*1_{p|alpha-s}). Jensen and the maximum cell mass imply the sum of the products on each shape is >=D'B' rho exp(-o(ell)). Summing gives (ii). The generation-7 exact progression formula transfers this to the asserted mean when log W=o(log X). No pointwise support is inferred.

## 3. Hybrid concentration with the enlarged exact-precision core

A further consequence combines the selector with the generation-9 stopped Bennett argument. Fix 0<kappa<2, delta>0, 0<theta<1/2. Choose 0<gamma<3 and 0<epsilon<1 so that

    gamma(1-a/2)<1,   gamma*a/2>2-kappa.

Such choices exist by taking gamma close to 3 from below and epsilon sufficiently small. Let y=ell^gamma, z=(log X)^theta. Define a squarefree core C of UNSELECTED inert p>3 consisting of p<=y and y<p<=z with m_p<=sqrt(y). Let J consist of the other unselected inert p<=z. Put W0=8*3^e3*prod_{p in S_*}p^e_p*prod_{p in C}p and W1=W0*prod_{p in J}p^e_p, with arbitrary e3>=3, e_p>=1 on S_* and J and log W1=o(log X).

**Hybrid theorem.** Uniformly in EVERY primitive parent class modulo W0, the fraction of refinements modulo W1 whose actual conditional mean of H is below c_delta (log X)^(3/2-delta) is at most

    2 exp(-c ell^(2-kappa) log log ell).

Use the measure mu of section 1 in the fixed parent class, mixed uniformly across the admissible shapes (each has BD cells). Its maximum mass is O(1/(K rho)). All selected primes, including any above z, are fixed in the parent. Their weights and that of 3 are >=1 on the support. The expected log penalty from C is O_epsilon(y^(1-a/2)): for the extra p>y with m_p<=sqrt y, the m term uses the same small-order sum, and the p term is bounded by y^(-b0) times the global log budget O(y). Hence this expected penalty is o(ell). Clip by keeping the cells with penalty <=delta ell/2, obtaining mu-mass >=1/2 by Markov. Let nu be mu conditioned on these cells. Its maximum mass is O(1/(K rho)); for p in J its collision mass is <=C_epsilon(m_p^(-a)+p^(-b0))=:f_p (at most twice the original bound).

Choose the refinement uniformly by CRT. At each tail prime p the exact local weights have mean 1, are bounded by 1+1/p, and the loss from 1+1/p is supported on a collision mod p, with mean 1/p and magnitude <=2. Reveal J in increasing m_p. Let M_j be the nu-average of the product of weights already revealed; M_0=1. This is a nonnegative martingale. Stop at first absolute deviation >=1/2. Before a live step, M_j<=3/2. Write P_j=prod_{q already exposed}(1+1/q), and Z for the nu-average of the previous product times the new loss. Then E[Z|past]=M_j/p, 0<=Z<=2P_j f_p. The increment D=M_j/p-Z has absolute cap 2P_j f_p+2/p and conditional variance <= E[Z^2|past]<=3P_j f_p/p. Stopped increments vanish. No independence of cells or of their masks is assumed.

The prefix bound from generation 9 applies unchanged: every prior prime exceeds y and has m_q<=m_p, so P_j<<sqrt(log(2m_p)/log y). This follows by splitting q at m_p^2, using the fixed-modulus inert Mertens product for the lower range and global order log budget O(m_p^2) for the upper range. Since m_p>sqrt y and p>y, the uniform increment cap is R0=O(y^(-a/2)). In a dyadic interval (Y,2Y], Y>=y, the same grouped-order sum at 2Y gives sum f_p/p << Y^(-a/2)/log Y. Multiplying by the prefix cap O(sqrt(log(4Y)/log y)) and summing the geometric series gives total conditional variance cap V0=O(y^(-a/2)/log y). Choose fixed positive constants in the caps, so R0/V0 is a constant times log y.

The self-contained stopped Bennett bound of generation 9 now gives crossing probability <=2 exp(-c y^(a/2) log log y), which is <=2 exp(-c' ell^(2-kappa) log log ell) eventually by the parameter choice. On the complement M_final>=1/2. Each retained core weight is >=exp(-delta ell/2); the full unweighted local sum thus satisfies

    U_W1 >= c K rho exp(-delta ell/2) M_final.

Because rho=exp(-o(ell)), the generation-7 progression formula and log W1=o(log X) imply the claimed mean threshold eventually, uniformly over every parent and all refinements outside the crossing event. The class fraction is a statement about CRT residues; the analogous integer fraction acquires only a factor 1+O(W1/X).

## 4. Limits

The hybrid result allows arbitrary selected composite-order core precision while retaining a nearly quadratic loglog exponent in the local-mean exceptional probability. It is weaker in tail cutoff and decay exponent than generation 9 with entirely squarefree core, but strictly enlarges the all-input exact-precision selector and combines it with concentration. The exponent is still o(log X), and conditional means do not control H at an individual integer. Unselected composite-order core primes, arithmetic outside the conductor, actual pointwise lower deviation, joint central-box intersection, effective threshold and finite bridge remain open. No full proof or disproof, Lean acceptance, submission or prize claim. The checked ten auxiliary declarations are untouched.
