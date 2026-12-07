# Large prime labels via high-order CRT capacity

2026-12-07. Written transfer using the existing unrestricted common-window midpoint bound, with separate exact finite audit. No Lean or stock verdict; no claim of historical priority.

## The local theorem

Fix integer t>=2, real 0<beta<1, gamma>=0, and fixed positive c,C. In a dyadic direction band X/2<d<=X, designate one prime power q(d)|d in [P,2P), where P is comparable to X^beta (constants c,C), and allow at most B<=C X^gamma residues for the starting phase modulo each designated q. Define

  theta = max((1-beta)/3, t(1+2beta+3gamma)/(3(t+3))).

If t beta > 1+theta, then for every epsilon>0, a sufficient length for independently placed rows of this band is O_epsilon(X^(theta+epsilon)). The constants can be uniform on compact ranges of beta, gamma with a strict positive margin in the inequality. In particular the exponent is strictly below 1/3 if beta>0 and t(2beta+3gamma)<3. Prime powers are allowed: two distinct powers of the same prime cannot lie in the half-open bin [P,2P), so distinct moduli in the bin are pairwise coprime.

The result follows from a group-support lower bound and a higher-order CRT capacity upper bound; it does not require the marked midpoint Fourier estimate for the labels in this larger range.

### Group expansion in the common window

We use UniformFourThirds.md, sections 1--5: for arbitrary-phase distinct periods in (X/2,X] with L even, common span at most XL slots and union size <=m (m rows), the sparse estimate is L^3 <<_eta X^eta m for each eta>0. The absolute version gives a sufficient local matching length C0 Y^(1/3) for periods in (Y/2,Y] in Y*ell slots (ell even and sufficiently large).

Let L be the chosen even candidate length; suppose the selected m rows have union U of size s<=m, in a common interval of XL slots. Split the rows into labels g=(q,a), a being the residue of the start modulo q. Write m_g for the number of rows, U_g for their union, and G for the number of nonempty labels. After subtracting a and dividing by q, each row in g has distinct integer step e=d/q in (Y/2,Y], Y=floor(X/q). (The strict lower bound follows from d>X/2 and Y<=X/q.) All starts may be independent.

Choose even ell_g comparable to (X/P)^(1/3), with ell_g>=C0 Y^(1/3). If L<2 ell_g then the desired first term already bounds L. Otherwise put W=Y ell_g. Slide a window of W integer slots over the normalized row union. A row of length L and step e is eligible when the window contains ell_g consecutive terms. The window-start intervals from the L-ell_g+1 possible segments overlap or are adjacent because W>=ell_g e. Their union has exactly W+(L-2ell_g+1)e starts, at least LY/4 (indeed W>=ell_g e and e>Y/2). At every window start the earlier local theorem supplies distinct representatives for all eligible rows inside U_g. Summing over starts, each normalized site is counted W times, so

  |U_g| >= L m_g/(4 ell_g) >> L m_g/(X/P)^(1/3).

Write z(u)=#{g:u belongs to U_g}. Then with W0=(X/P)^(1/3),

  sum_(u in U) z(u) = sum_g |U_g| >> m L/W0.                 (1)

### CRT t-wise capacity

A fixed site belongs to at most one phase label for each q. Thus any t-element set of labels meeting at a site uses t pairwise coprime moduli. If P^t > XL-1, the product of those moduli is larger than the span, and their common congruence class contains at most one site in the window. It follows, even with arbitrary phases, that

  sum_(u in U) binom(z(u),t) <= binom(G,t).

For integers z>=0, t! binom(z,t) >= (z-t+1)_+^t. Apply the power-mean inequality to the nonnegative numbers (z(u)-t+1)_+ to obtain

  sum z(u) <= (t-1)s + (t! binom(G,t))^(1/t) s^(1-1/t)
            <= (t-1)s + G s^(1-1/t).                       (2)

There are at most 2P possible moduli and at most B labels per modulus, hence G<=2BP (rounding constants harmless). Combining (1),(2) and s<=m gives the exact useful local bound

  L <<_t W0(1 + BP m^(-1/t)).                              (3)

Here and below the empty family is harmless. Strict span is needed: two sites separated by the product can lie in all t congruences. For distinct noncoprime moduli the product is not the lcm; this is why arbitrary composite labels cannot replace prime powers here.

Use m >>_eta L^3 X^(-eta) from the unmarked sparse midpoint estimate. Substitution into (3) implies, for a deficient family,

  L <<_(t,eta) max(W0, (W0 BP X^(eta/t))^(t/(t+3))).         (4)

For a given beta, gamma, take L to be the least even integer >= C' X^(theta+e) with e>0 small compared with both the requested epsilon and t beta-1-theta. Choose eta sufficiently small relative to e. For large X, P^t>XL-1 and (4) contradicts this L. If L is bounded or X is small, adjust constants. We choose the length rather than require the product condition at all larger L; longer rows can be truncated. This proves the common-window theorem.

For arbitrary independent placements, slide windows of XL slots across the original band of k>=2L terms per row, as in MediumCompositeDivisorLabels.md section 4. Every row is eligible in at least kX/4 windows; each site lies in XL windows. Local Hall matching of the eligible rows thus gives |union|>=k m/(4L) for every subfamily of the marked bin. If there are several direction bands or dyadic modulus bins, sum m_bin<=4 L_bin |union|/k; k>=4 sum L_bin suffices (take the maximum with 2 max L_bin). For any fixed exponent ranges satisfying strict margin, O(log X) dyadic modulus bins occur per band and their local lengths are bounded by X^(theta_max+e). The logarithm is absorbed in epsilon. The dyadic sum over X is geometric. The same proof covers a union of finitely many ranges with distinct t values. In an ordinary interval one may alternatively allocate separate disjoint blocks for each bin. The existing gap-lift theorem FiniteModulus.md transfers these restricted results to sufficiently large cyclic moduli without changing the integer budget, provided the same phase labels lift; for this statement choose a modulus divisible by all designated q, e.g. a sufficiently large multiple of lcm(1,...,n). No unrestricted modular claim.

## Concrete polynomial savings and a smaller residual class

For B=1, t=4 gives theta=max((1-beta)/3,(4+8 beta)/21)=(4+8 beta)/21 on [33/100,37/100]. The margin 4 beta-1-theta is increasing and positive at 33/100 (2/525). The maximum exponent is (4+8*(37/100))/21=58/175. Thus every family with a designated prime power q in [d^(33/100),d^(37/100)] admits independently placed true-multiple matching at length O_epsilon(n^(58/175+epsilon)), hence interval width O_epsilon(n^(233/175+epsilon)). Here q in a dyadic band comparable to X^beta; factors arising from d>X/2 change only constants. More precisely for q near the endpoints use beta=log(P)/log(X), clamped to the interval, since P and X^beta remain comparable. The margin is uniform. This large-label result is separate from the medium-composite theorem, which assumes its upper label exponent b<1/3.

Two further example ranges (same conditions, all phases per label fixed): t=3 for beta in [45/100,49/100] gives theta=(1+2 beta)/6 <=33/100; t=2 for beta in [66/100,74/100] gives theta=2(1+2 beta)/15 <=124/375. Both have a strict product margin. Their corresponding interval exponents are 133/100 and 499/375, respectively. These ranges also apply to prime powers, not arbitrary composite labels. With B polynomially growing use the general theta formula and strict inequalities.

Combine the t=4 range with MediumCompositeDivisorLabels.md at a=1/14, b=33/100, B=1. The latter yields length exponent max((2-a)/6,(2+b)/7)=233/700, which exceeds 58/175=232/700. Hence all periods admitting a divisor in [d^(1/14),d^(33/100)] OR a prime power in [d^(33/100),d^(37/100)] match in width O_epsilon(n^(933/700+epsilon)). The union of the covered classes uses separate blocks or the sliding-window summation above. The saving from 4/3 is 1/2100 before epsilon. No unrestricted exponent improvement is claimed.

Every d>1 not in this combined class has the following necessary factorization:

  d = r p_1 ... p_j, r<d^(1/14), j<=2, p_i>d^(37/100),

with prime factors counted with multiplicity. Indeed no prime factor lies between d^(1/14) and d^(37/100); if the product r of smaller prime factors first crosses d^(1/14), the first-crossing product is below d^(1/7)<=d^(33/100), a forbidden divisor. Three prime factors each greater than d^(37/100) would exceed d. This strictly strengthens the prior at-most-three-large-prime residual reduction. If desired, additionally discard periods with a prime in either of the two further ranges above; these have a stronger exponent than 933/700. The remaining pure primes and hard two-large-prime families still obstruct the unrestricted prize. No converse to this factorization is asserted.

The audit checks actual label-site sets in integer windows, higher-order CRT uniqueness, exact binomial moments and power-mean inequalities, scaled group window eligibility and two necessity controls. It is a finite arithmetic audit of the new transfer, not verification of the imported analytic result or of the unrestricted conjecture.

## Sharpening: non-strict CRT capacity and density-adaptive groups

The preceding strict-span theorem is valid, but the following stronger argument removes its product restriction and substantially improves the unconditional residual class. It is important to retain the CRT multiplicity when the modulus product is smaller than the window rather than simply discard that case.

For any fixed t>=2, in the same notation, a t-tuple of labels meeting a site has at most 1+(XL-1)/P^t occupied sites in common. Distinct powers in a dyadic bin are pairwise coprime, while unequal phases of a single modulus are disjoint. Hence, putting T=1+XL/P^t,

  sum binom(z(u),t) <= T binom(G,t),
  sum z(u) <= (t-1)s + T^(1/t) G s^(1-1/t).               (5)

These hold without a strict span condition.

We improve (1) by adapting the quotient length to the number of rows in each label. The imported local sparse midpoint estimate implies that for at most 2R distinct quotient periods in (Y/2,Y], matching is possible at any even length ell >= C_eta X^eta R^(1/3) in Y*ell slots, uniformly Y<=X and independently chosen starts. Indeed any deficient subfamily of size m'<=2R would obey ell^3 <<_eta Y^(3eta) m' after choosing the exponent parameter appropriately. Increase C_eta so the inequality is impossible. The same sliding-window calculation as before then gives

  |U_g| >>_eta L m_g/(X^eta R^(1/3))                       (6)

for each label of size R<=m_g<2R, provided L>=2ell. Here m_g<=floor(X/q)<=X/P, so if the latter condition fails for any group, L <<_eta X^eta (X/P)^(1/3), already the first term of the improved bound below.

Partition the nonempty labels by dyadic group sizes R. There are at most 1+floor(log_2 X) classes. Retain a class containing m_*>=m/(1+floor(log_2 X)) rows, with G_* labels. Let its union be U_* subset U. Its site count is at most s<=m<=O(log(2X))m_*. In particular we do NOT assume that this class by itself is Hall deficient. Summing (6) and applying (5) to this class yields, absorbing logarithms into the arbitrarily small exponent eta,

  L <<_eta,t X^eta R^(1/3)(1+T^(1/t) G_* m_*^(-1/t)).
  
Since R G_*<=m_* and G_*<=2BP, this gives

  L <<_eta,t X^eta [(X/P)^(1/3)
              + T^(1/t) m_*^(1/3-1/t) (BP)^(2/3)].       (7)

Here and in the next formulas eta may change by a fixed factor: all statements hold for every positive eta, so relabeling the arbitrarily small parameter is legitimate. For t>=3 the exponent of m_* is nonnegative and m_*<=X. Since T^(1/t) <= 1+(XL/P^t)^(1/t), we get

  L <<_eta,t X^eta [(X/P)^(1/3)
      + X^(1/3-1/t) (BP)^(2/3)
      + X^(1/3) B^(2/3) P^(-1/3) L^(1/t)].

At least one term dominates L up to a constant; solving the third one for L proves that a sufficient local exponent, with an arbitrarily small positive loss, is

  Theta_t(beta,gamma) = max( (1-beta)/3,
             1/3-1/t+2(beta+gamma)/3,
             t(1-beta+2gamma)/(3(t-1)) ),   t>=3.          (8)

For t=2 use the original sparse midpoint estimate on the original deficient family and m_*>=m/O(log X), obtaining m_*^(-1/6) <<_eta X^eta L^(-1/2). Substituting in (7), the two terms from T give respectively X^eta (BP)^(2/3)L^(-1/2) and X^eta X^(1/2)B^(2/3)P^(-1/3). Thus

  Theta_2(beta,gamma) = max( (1-beta)/3,
             4(beta+gamma)/9,
             1/2-beta/3+2gamma/3 ).                      (9)

The exponent assertions require no t beta > 1+Theta condition. The candidate L is even and larger than the respective obstruction threshold, and all positive powers of X used to absorb constants are chosen smaller than the requested final epsilon. As before, the ordinary window averaging and summation over scale and mark bins give independently placed rows with a sufficient length O_epsilon(n^(Theta_max+epsilon)) uniformly over compact exponent ranges. The formulas remain true for B=1 and all genuine multiples, or for independently specified phases under the stated B bound. They do not cover arbitrary phases without a bound on B. The earlier strict theorem can be retained as an alternative bound for parameters where it is better.

For B=1, (8) gives a strict polynomial saving for every beta in (1/t,3/(2t)) when t>=3. These intervals overlap for consecutive t>=3, covering all 0<beta<1/2. Formula (9) gives a saving for 1/2<beta<3/4. These are the actual intervals of strict saving of the displayed sufficient exponents, not a claim about optimal exponents. At beta=1/2 both (8) for t=3 and (9) reach the four-thirds obstruction threshold; the present counting cannot by itself improve that balanced case.

### A sharper unconditional residual theorem

For any fixed 0<a<=1/14, put b=10/37. Use MediumCompositeDivisorLabels.md for a divisor in [d^a,d^b], B=1. Its sufficient length exponent is max(1/3-a/6,12/37), since (2+b)/7=12/37. Use (8) with t=4 for a prime power in [d^b,d^(9/25)], and with t=3 for a prime power in [d^(9/25),d^(18/37)]. In the t=4 interval the second term is at most 1/12+6/25=97/300<12/37, while the third term is at most (4/9)(1-10/37)=12/37. In the t=3 interval the second term is at most 12/37 and the third at most 8/25<12/37. The first terms are smaller throughout. Partition by direction bands and dyadic mark bins exactly as above; a direction's chosen exponent is measured relative to d, but replacing d by X changes P only by a factor bounded absolutely. The bounds extend to the full union of the three covered classes, using disjoint interval blocks or the previous separate-placement window summation. Hence this union has sufficient interval width

  O_(a,epsilon)(n^(1+max(1/3-a/6,12/37)+epsilon)).

Taking a=1/14, the exponent is 49/37+epsilon, strictly below 4/3 by any saving <1/111. This improves the previous 37/28 and 933/700 structured bounds for a larger covered class. Every uncovered d>1 necessarily has

  d = r p_1 ... p_j,  r<d^a, j<=2, p_i>d^(18/37),

with multiplicities included. The small-prime product r is below d^a by first crossing: a first divisor reaching d^a would be below d^(2a)<=d^(1/7)<d^b, a forbidden divisor. No prime factor lies in [d^a,d^(18/37)], by the union of the ranges. Three large factors are impossible. In the two-factor case both primes also satisfy p_i<d^(19/37), and r<d^(1/37) in addition to r<d^a. In the one-factor case p_1>d^(1-a). Thus the only residual families needed for a polynomial improvement are a small cofactor times a single very large prime, or a small cofactor times two nearly balanced large primes. The case d=1 can be handled by one separate slot. No converse or global exponent improvement is asserted.

## Conditional quantitative transfer: any prime polynomial saving implies one for all divisors

This gives a substantially different quantitative reduction from the h(n)^2 log(n)/n transfer in PrimeTransfer.md. Let h(N) be the uniform width in integer slots required to choose distinct multiples of every prime <=N. Suppose for some fixed 0<delta<=1/12,

  h(N) <= C N^(4/3-delta).

(The restriction on delta costs nothing for the question of existence of a positive polynomial saving: replace a larger delta by 1/12.) Set theta=1/3-delta. The new result is the conditional implication

  F(n) = O_(delta,C,epsilon)(n^(4/3-delta/24+epsilon))
                    for every epsilon>0,                 (10)

where F is the all-period uniform width in slots, with the usual +1 for a strict interval length. Thus existence of ANY positive polynomial saving below 4/3 for primes is equivalent to existence of one for all periods. The reverse implication is immediate by restriction. This does not assume or prove the prime improvement.

### Prime input at long row lengths

We need a support estimate from h, not an unproved matching claim for arbitrary truncated rows. For distinct prime steps e in (Y/2,Y], CRT shows that the same h(Y) guarantees distinct representatives in any interval of h(Y) slots even for arbitrary independent residue classes modulo those primes. Indeed translate the interval by an integer t chosen with t+a_e=0 mod e for all e; the moduli are pairwise coprime. Choose t large positive if the input uniform width is only stated for nonnegative offsets.

Let each such row have L terms with arbitrary start. Slide windows of H=h(Y) slots across the integer line, retaining a row only if the entire window lies between its first and last terms, inclusive. All points of its residue class in such a window are actual sites of the row, not additional terms outside the truncated block. If L>=8H/Y+4, each row is eligible for (L-1)e-H+2 >= LY/4 integer window starts. CRT and h(Y) give distinct representatives for all eligible rows at every start. Summing, since each site belongs to H windows, proves for m' such prime rows

  |union| >= LY m'/(4H) >> L m'/Y^theta.                  (11)

This argument includes independently placed prime rows and arbitrary phases; it is not a formal or external claim about their near-linear width.

### The residual balanced two-prime family

Consider now distinct directions d=pq in (X/2,X] with p,q primes and p<=q, and p>=c X^(18/37) (some fixed c>0). Designate the smaller p and take a dyadic mark bin P~X^beta, beta in [18/37,1/2], up to bounded factors. For genuine multiples there is a single phase per p. In each label p, divide the sites by p; the steps q are distinct primes in (Y/2,Y] for Y=floor(X/p). Equation (11) gives sum_g |U_g| >> mL/W with W=(X/P)^theta, provided L>=C' W. If that condition fails, L is already bounded by W. In a common window of XL slots with s<=m, the strict 3-wise CRT moment (2) applies at any chosen L=O(X^(1/3)), since 3*(18/37)>4/3. With G<=2P and the original sparse bound m>>_eta L^3 X^(-eta),

  L << W(1+P m^(-1/3))
    <<_eta W(1+P X^eta/L).

Consequently the obstruction threshold is O_eta(X^eta max(W,sqrt(WP))). Uniformly for the given beta range, theta(1-beta) <= theta*19/37 < (1+theta)/4, and (theta(1-beta)+beta)/2 <= (1+theta)/4 (theta<1). Thus an even local candidate length of exponent

  theta_s=(1+theta)/4 = 1/3-delta/4

plus a sufficiently small positive loss contradicts deficiency; its exponent can be chosen below 1/3 so the strict CRT condition holds. Sum the dyadic bins and scales, absorbing logarithms, or allocate disjoint interval blocks. This proves a uniform width O_epsilon(N^(1+theta_s+epsilon)) for the balanced two-prime directions pq with p>= (pq)^(18/37). For independent starts with a shared phase at each p, the same sliding argument also applies, but genuine multiples suffice for (10).

### Removing the small cofactors and assembling all periods

Take a=delta/4, so 0<a<=1/48<1/14. The unconditional covered class above has length exponent max(1/3-a/6,12/37)=1/3-delta/24 because delta<=1/12. Reserve a block of the corresponding width.

The remaining periods d>1 factor as r*p or r*p*q with r<d^a<=n^a and, in the two-prime case, p,q>d^(18/37). For each integer r<=n^a allocate a separate block; within it divide the multiples of r by r. The resulting positive directions are distinct within the r group and at most N=floor(n/r). A one-prime quotient is covered by the assumed h(N), and a two-prime quotient pq has min(p,q)>d^(18/37)>=(pq)^(18/37), so the balanced theorem covers it. Use separate sub-blocks for the two types. Any ordinary block of r*H slots contains at least H consecutive multiples of r, whose normalized quotients occupy H consecutive integer slots; no phase alignment of different r groups is needed. The two types require O_epsilon(r (n/r)^(1+theta_s+epsilon)) slots (theta<theta_s, and rounding is absorbed). Summing over r,

  sum_(r<=n^a) O_epsilon(n^(1+theta_s+epsilon) r^(-theta_s-epsilon))
    <<_epsilon n^(1+theta_s+epsilon+a(1-theta_s))
  
for small positive epsilon, using theta_s<1. The residual exponent saving before epsilon is

  delta/4 - (delta/4)(2/3+delta/4)
     = delta(1/12-delta/16) >= 5 delta/64 > delta/24

for delta<=1/12 (the lower bound is 1/12-1/192=5/64). Hence the covered class dominates, proving (10) after adjusting epsilon and adding one slot for d=1. This is a conditional quantitative reduction of polynomial improvement, not the full near-linear conjecture or unrestricted modular child. It also does not claim a historical novelty determination. The prime bound is still the missing input. All polynomial improvement statements in this manuscript are written mathematical deductions conditional on the earlier written local midpoint theorem (and (10) additionally on the specified new prime bound); none has a Lean or official acceptance verdict.
