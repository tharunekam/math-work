# Uniform clipped lower-tail bound for the finite local support model

Generation 8, ordinary mathematics. This is a lower-tail theorem for the exact finite-conductor **conditional mean model**, not a lower-tail theorem for the integer support count itself. The full registered Sun conjecture remains IN_PROGRESS.

## 1. Statement and conductor selection

Use the physical multiset of offsets and admissible dyadic shapes in bilinear-pointwise.md, with B,D comparable to log X, all offsets at most X^eta (fixed 0<eta<1/2), and K comparable to (log X)^2. Fix any primitive phase modulo 8. Let H(n) count physical cells for which n-s is a binary norm. Use the exact weights w_{p,e} and the unweighted mean formula (1) of prime-power-support-mean.md. At an inert prime and precision e>=1 the weight is between 0 and 1+1/p, has average 1 over residues modulo p^e, and its loss from 1+1/p is supported on the zero residue modulo p. Split primes can be omitted because their weight is 1.

Fix 0<delta<1, 0<theta<1, and a positive integer E. Write ell=log log X. Set kappa=delta/4800, y=(kappa ell)^3, T=sqrt(y), z=(log X)^theta. Work for sufficiently large X, so y>=3, z>y, and z<=min(B,D). For inert p>3 put m_p=min(ord_p(9),ord_p(25)). Define the **core** C to consist of inert primes p<=y and also all inert primes y<p<=z with m_p<=T. Define the **tail** J to consist of the other inert primes p<=z. Let

    W0=8 prod_{p in C} p,
    W1=W0 prod_{p in J} p^{e_p},

where 1<=e_p<=E may be chosen arbitrarily (in particular e_p=2 or 3). Core precisions are kept at one. The conductor W0 has log W0=O(ell^3), while W1=X^{o(1)}.

**Theorem.** Uniformly for every admissible class alpha modulo W0, the proportion of refinements beta modulo W1 (beta=alpha mod W0) whose actual support-count progression mean on [X,2X) is less than c_delta (log X)^{3/2-delta} is at most

    2 exp(-c_{delta,theta} ell^{3/2} sqrt(log ell)).

The constants are positive for fixed parameters, and the threshold is asymptotic. The same estimate with a harmless factor 1+O(W1/X) holds for the proportion of integers in the parent progression that lie in those exceptional refined classes. The assertion is about actual conditional **means** on refined progressions, not individual H(n). No assertion of positivity at every refinement, or of no integer exceptions, is made.

## 2. Select a large clipped subset at the core

Write f_p=4(6 m_p^{-4/3}+p^{-3/4}) for inert p>3. By (3)-(4) of order-coset-conservative-baseline.md, for each residue n mod p the fraction of physical cells with p|n-s is at most f_p: incomplete periods cost at most 4 since p<=z<=min(B,D). This also bounds the multiset over all shapes. If n=0 mod p there are no collisions, as explained in that note.

For fixed alpha define the core penalty

    l_s = sum_{p in C, p|alpha-s} log(p+1).

The squarefree core weight is C0 exp(-l_s), with C0=prod_{p in C}(1+1/p). At p=3 the penalty is at most log 4. At inert 3<p<=y the average penalty is at most 168 F_y y^{1/3}<=672 y^{1/3} by (5) in the same note. For extra core primes, group by m_p=m. The sum of their log p is at most m log225, because such p divide (9^m-1)(25^m-1). Thus, using log(p+1)<=2 log p, sum_{m<=T} m^{-1/3}<=1.5 T^{2/3}, sum_{m<=T} m<=T^2, and log225<6, their contribution to the average penalty is at most

    8[6 log225 (1.5 T^{2/3}) + y^{-3/4} log225 T^2]
    <=432 y^{1/3}+48 y^{1/4}.

Consequently K^{-1}sum_s l_s <=1200 y^{1/3}. The same grouped-prime logarithm bound, with theta_Chebyshev(y)<=3y, proves log W0<=log8+3y+6T^2=log8+9y. Also log W1<=log8+3E z=O(z)=o(log X).

Let G be the submultiset of cells with l_s<=2400 y^{1/3}. Markov's inequality gives |G|>=K/2 (including multiplicity). For every cell of G the core weight is at least C0 exp(-2400 y^{1/3})=C0 exp(-delta ell/2). Crucially, we now use the **unweighted** average on this large subset, instead of dividing by an actual core mean that may be much smaller than K. Thus for every refinement,

    U_{W1}(beta) >= C0 exp(-delta ell/2) |G| M_J(beta),

where M_J is the average on G of the product of the tail local weights. This comparison is deterministic, including if some weights vanish. The subset depends on alpha but none of the still-random tail residues. For every tail prime, the collision fraction on G is at most 2 f_p, and

    f_p<=28 y^{-2/3},

because m_p>T and p>y. This includes arbitrary actual incomplete exponent periods and does not presume independent offsets.

## 3. Martingale increments and a uniform variance bound

Choose beta uniformly among the refinements of alpha. By CRT the tail residues modulo p^{e_p} are independent and uniform. Reveal them in any fixed order. Define M_j to be the average on G of the product of the first j local weights; M_0=1. The exact mean-one identity proves that this is a martingale. Define

    P=prod_{p in J}(1+1/p).

Every partial product is in [0,P]. At the next prime p write F_s for the product already revealed at cell s, and L_s=(1+1/p)-w_{p,e_p}(beta-s). Then 0<=L_s<=1+1/p, L_s=0 unless p|beta-s, and its conditional mean is 1/p. With Z=|G|^{-1}sum_{s in G} F_s L_s, the increment satisfies

    M_j-M_{j-1}=M_{j-1}/p-Z,
    E[Z|past]=M_{j-1}/p,
    0<=Z<=4 P f_p.

The last inequality follows from |G|>=K/2 and the uniform physical collision bound, not any independence between cells.

Stop at the first index at which |M_j-1|>=1/2 (or at the last index if there is no such crossing), and keep the stopped process constant thereafter. Before an active increment M_{j-1}<=3/2. Since the increment is a difference of nonnegative quantities, its absolute value is at most 4P f_p+2/p<=R, where

    R=120 P y^{-2/3}.

Its conditional variance is at most E[Z^2|past]<=4P f_p E[Z|past]<=6P f_p/p. The same bounds hold after stopping, when the increment is zero.

There is a summable deterministic bound for the variances. In the dyadic interval (Y,2Y], the weighted order sum in section 3 of order-coset-conservative-baseline.md gives sum log(p) m_p^{-4/3}<=12(2Y)^{1/3}, and the other term satisfies sum log(p) p^{-3/4}<=12(2Y)^{1/4}. Dividing by Y log Y and using the definition of f_p gives sum_{Y<p<=2Y} f_p/p << Y^{-2/3}/log Y. Summing dyadic intervals for Y>=y proves

    V := sum of deterministic conditional variance bounds
       <= C P y^{-2/3}/log y.

The constant is absolute. In particular V/R=O(1/log y), regardless of the number of tail primes. The stopping is important: it replaces the second factor P in the naive variance bound by the constant 3/2.

## 4. Exponential lower-tail estimate

For completeness the required elementary stopped-martingale argument does not invoke a black-box concentration theorem. If D is an active or stopped increment, |D|<=R and E[D|past]=0. For lambda=1/(2R), the elementary inequality exp(t)<=1+t+t^2 for |t|<=1/2 gives E exp(+/-lambda D)|past <= exp(lambda^2 v_p), where v_p is its deterministic conditional variance bound above. Iterating conditional expectation, then applying Markov to the two signs, shows that the probability of an absolute terminal deviation at least 1/2 of the stopped martingale is at most

    2 exp(-1/(4R)+V/(4R^2)) <= 2 exp(-1/(8R)),

once y is large enough that V<=R/2. This bounds the probability of ANY crossing, and hence in particular Pr(M_J<1/2). If J is empty the assertion is immediate.

The classical Mertens product estimate in the two odd residue classes modulo 4 (from the fixed-modulus prime number theorem and partial summation) gives P<<sqrt(log z/log y); here it is an upper bound on the product over *all* inert primes in (y,z], so omitting core primes can only help. Consequently R<<_{delta,theta} ell^{-3/2}/sqrt(log ell), and the displayed crossing probability is at most 2 exp(-c_{delta,theta} ell^{3/2} sqrt(log ell)).

## 5. Transfer to the actual progression mean and the precise gap

Outside the exceptional refined classes M_J>=1/2, so U_{W1}(beta)>=C0 K exp(-delta ell/2)/4>=K (log X)^{-delta/2}/4. Formula (1) of prime-power-support-mean.md applies uniformly since W1=X^{o(1)}; its relative error tends to zero, and in the forced-zero case it is exact. Thus the actual conditional mean of H in every such refinement is at least a positive constant times K(log X)^{-1/2-delta/2}, which for sufficiently large X exceeds c_delta (log X)^{3/2-delta}. Comparing the child sizes X/W1+O(1) with the parent size X/W0+O(1) multiplies the exceptional proportion by at most 1+O(W1/X). This transfer uses the exact prime-power mean theorem, not any assumed correlations of H.

This is a nontrivial lower-deviation theorem for a conservative, clipped, finite local model, uniformly over *every* core progression, at a tail cutoff that is a positive power of log X. The core must include the exceptional small-order primes; merely truncating at y does not give the increment cap used here. Both the conductor and its exceptional set are explicit. It covers genuine odd-valuation losses at the tail primes (choose e_p>=2) and requires no Wieferich assumptions. It does not refine the core primes to higher precision, nor control primes beyond z.

Most importantly, the exponent in the exceptional probability is a power of log log X, not log X. The number of remaining potential exceptional integers may be enormous. In addition, a positive conditional mean on a progression says nothing pointwise about H. To complete the Sun conjecture, the unresolved estimate must control actual lower deviations of H from a conservative center and eliminate every exception, or provide joint central-box intersection. The finite local argument does neither. No new Lean acceptance, complete proof/disproof, prize claim or upstream submission is made. The ten prior checked auxiliary declarations are unchanged.
