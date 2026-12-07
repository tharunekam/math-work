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
