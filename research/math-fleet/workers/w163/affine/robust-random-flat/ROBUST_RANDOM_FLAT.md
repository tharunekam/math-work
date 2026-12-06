# Sharp overlap and adversarial edit barriers for random direction templates

Continuation of ../random-flat/RANDOM_FLAT_THRESHOLD.md and ../polynomial-lift/DENSE_SET_FLATS.md. These results constrain the *old direction template*, not just graph lifts. They use the previously established joint compatibility ranks, standard Gaussian subspace incidence, Janson's inequality and Cauchy–Schwarz. No external novelty or root-solution claim.

Write V=F2^m, q=2^d, d>=3, L(j)=(2^j-1)(2^j-2)/6 (j>=0), M=L(m), L=L(d), and D(j)=L(j)-(2^j-1-j). In particular D(0)=D(1)=D(2)=0. Give the M two-dimensional direction spaces independent fair signs. A compatible d-space is one whose line sign vector is in the normalized coboundary code, as characterized in RANDOM_FLAT_THRESHOLD.md.

## 1. A sharper Janson exponent

Let P be ANY deterministic family of d-spaces of Gaussian density rho>0. Fix b in F2. Define X_b as the number of H in P all of whose L lines have sign b. Assume

    Lambda = m-2d-(L(d)-1)/(d-2) >= 5.

Then

    Pr(X_b=0) <= exp(-rho*M/(8 L^2)).                 (1)

Proof. For a fixed H, choose uniform d-space K. The probability K contains a specified line of H is exactly L/M by double counting line-space incidences. Hence Pr(dim(H cap K)=2) <= L^2/M. For h>=3, first choose any shared line P0 of H, and condition on P0<=K. In the quotient by P0, the intersection of the two (d-2)-spaces has dimension h-2. The Gaussian estimate from RANDOM_FLAT_THRESHOLD.md with ambient m-2 gives

    Pr(dim(H cap K)=h) <= (L^2/M) *16*2^(-(h-2)(m-2d+h)).

This bound uses a union over the L choices of P0, not a conditional independence assumption. In particular it includes h=d, the diagonal. The sequence L(j) has increasing increments: L(j+1)-L(j)=2^j(2^j-1)/2. Averaging the increments from j=2 to h-1 gives (L(h)-1)/(h-2) <= (L(d)-1)/(d-2), since L(2)=1. Thus

    sum_{h>=2} Pr(dim(H cap K)=h)*2^L(h)
      <= (2 L^2/M)*(1+16 sum_{s>=1}2^(-s Lambda))
      <= 4 L^2/M.

The last inequality uses Lambda>=5 (16/(2^5-1)<1). For each H in P, restricting K to P increases the nonnegative expectation by at most rho^(-1). The indicators of all-b lines are independent Bernoulli bits; events X_b counts are monotone cylinder events, and the intersection of their line-variable sets is nonempty exactly when h>=2. Their joint probabilities are 2^(-2L+L(h)). For the ordered Janson overlap sum Delta including the diagonal, the preceding bound yields Delta/(E X_b)^2 <= 4 L^2/(rho*M). The standard form Pr(X_b=0)<=exp(-(E X_b)^2/(2 Delta)) proves (1). No monotonicity is asserted for general compatible events.

This is exponentially sharper than the previous coarse exponent 2^(2 lambda) near the flat threshold. In particular the scale m >= (1+epsilon)L(d)/d with fixed epsilon>0 satisfies Lambda>=5 for all sufficiently large d.

### 1a. Arbitrary dependent old-template distributions

For P all d-spaces, every avoiding template (no compatible d-space) has X_b=0 for either fixed b. Consequently the number of avoiding templates is at most

    2^M exp(-M/(8 L^2)).

More generally if a random sign vector has min-entropy at least M-B bits (every atom has probability <=2^(B-M)), then its failure probability is at most

    2^B exp(-M/(8 L^2)).

This includes arbitrary affine code ensembles of codimension B, and non-linear or nonuniform dependent ensembles satisfying the atom bound. For B<=M/(16 ln(2) L^2) it is <=exp(-M/(16 L^2)). Thus at the target scale, constructions with only o(M/L^2) bits of min-entropy loss from the full old-template ensemble cannot typically eliminate compatible flats. The result counts avoiding templates, not the impossibility of all particular low-complexity constructions.

### 1b. Sharper uniform dense-set theorem

Let R>=0 integer and m>=R q+d+1. The cube argument of DENSE_SET_FLATS.md gives, for every deterministic S of size >=2^(m-R), a family of directions admitting an S-contained coset of Gaussian density rho>=2^(-Rq-3). Apply (1) to that family for both signs and union bound over all <=2^(2^m) subsets. Failure of the simultaneous dense-set property is at most

    2^(2^m+1) exp(-M/(64 L^2 2^(Rq))).

Because M~2^(2m)/6 and L~2^(2d)/6, the bound tends to zero if m-Rq-4d -> +infinity (as well as the above size and Lambda hypotheses). This replaces the prior sufficient m-Rq-4d-2L/d -> +infinity. In particular arbitrary adaptive switched graph rank <=R remains obstructed essentially up to the sharper boundary Rq=m-O(d), provided the random template is a fixed relative amount above the leading flat threshold. No claim is made for arbitrary high-rank graphs.

## 2. Uniform resilience under adaptive old-line edits (larger radius, weaker tail)

This part works with *all* compatible flats, not just constant-sign flats. Let F=[m-2 d-2]_2 be the number of d-spaces through each fixed line P0, p=2^(-D(d)), and nu=F p. For each line e let Y_e count compatible d-spaces containing e. Let X count all compatible d-spaces, so sum_e Y_e=L X and E X=M nu/L. Define

    Z=(1/M) sum_e (Y_e/nu-1)^2.

The joint compatibility probability from RANDOM_FLAT_THRESHOLD.md is exact, 2^(-2D(d)+D(h)). In particular two spaces meeting in their fixed line alone have independent good events (D(2)=0). Given the fixed line, use the quotient Gaussian overlap bound as in part 1. The increment identity D(j+1)-D(j)=(2^j-1)(2^j-2)/2, with D(2)=0, gives D(h)/(h-2)<=D(d)/(d-2) for h>=3. Set

    lambda2=m-2d-D(d)/(d-2)>0.

Then the normalized variance of Y_e (same for every e) is <=16 sum_{s>=1}2^(-s lambda2)=16/(2^lambda2-1). Therefore E Z<=16/(2^lambda2-1).

Fix 0<delta<1. Markov gives

    Pr(Z>delta^2/(16 L)) <= 256 L/(delta^2 (2^lambda2-1)).          (2)

On the complementary event, simultaneously for EVERY edit set T of at most (1-delta)M/L lines, at least (delta/2) E X of the originally compatible d-spaces remain compatible. Indeed any changed compatibility must touch an edited line. Put a=|T|/M. By Cauchy-Schwarz,

    X/(E X) >= 1-sqrt(Z),
    (# originally good spaces touching T)/(E X)
       <= L sum_{e in T} Y_e/(M nu)
       <= L(a+sqrt(a Z)).

Using a<= (1-delta)/L and Z<=delta^2/(16 L), one has L a<=1-delta, L sqrt(aZ)<=delta/4, and sqrt(Z)<=delta/4. Subtract to obtain at least delta/2 times E X untouched good spaces. The edits may be selected after seeing the random template and may be completely adversarial. There is no union bound over edit sets.

A global coboundary can also be added before or after the arbitrary edits for free: its restriction to any subspace is itself a coboundary, so it changes none of the compatibility statuses. Thus (2) proves a lower bound in the quotient Hamming metric modulo the full global coboundary code. If lambda2-log2 L tends to infinity, this excludes with probability tending to one all avoiding templates at quotient Hamming distance <=(1-delta)M/L from a random template. This is an absolute edit budget of order M/L, substantially larger than the M/L^2 entropy-deficit budget of part 1a; these are different notions and neither implies the other. The condition holds at any fixed relative margin above m~4^d/(6d).

## 3. Scope and next step

An old-template construction cannot merely impose a small min-entropy loss, or repair a typical direction template with fewer than about M/L line modifications (even after arbitrary coboundary gauge). This narrows the nonrandom-old-template route. The random old-template and low-rank graph joint obstruction has a sharper explicit threshold as well. Neither result excludes exceptionally structured avoiding templates, nor addresses arbitrary graphs with no large switch-homogeneous subsets. The unrestricted comparison log R_3(k,k)/k^2 remains unresolved. All prior priority exclusions remain in force. No official root checker or upstream filing.
