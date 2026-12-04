# C35: polynomial-height improvement for the full transport grid

New effective necessary conditions for JSP-000550 / Erdős 677, not a solution. All logarithms below are natural.

## Theorem

Let k>=3, n>=0, m>=n+k, and suppose the later interval LCM divides the earlier one. Put T=log m and L=log(2k). If T>400 k^6 L, every cross-block gcd g_ij=gcd(n+i,m+j) satisfies

    m^(1/(3k-2)) < g_ij < m^(1/(k-2/3)).

Each cell contains a distinct prime base with a common power exceeding k; there are at least k^2 shared prime bases. Moreover

    T/k - 41 k(k-1) sqrt(T L) <= log g_ij <= T/k + 41 k sqrt(T L).

For an integer c>=2, if T>100 c^2 k^6 L, the upper exponent can be replaced by 1/(k-4/(3c)) and the lower exponent by 1-(k-1)/(k-4/(3c)). In particular c=4 gives g_ij<m^(3/20) at k=7 under T>1600*7^6 log(14), sufficient for the shifted-square 8/3 exponent of C33 at this lower threshold.

## 1. Inputs and integral local jets

Write P(z)=product_{i=1}^k(z+i), P(m)/P(n)=b/a in lowest terms. The defect valuation argument in C34 gives 1<=a<b<=k!. The uniform imprimitive theorem there implies that alpha=(b/a)^(1/k) has degree exactly k at the heights considered here: the alternative has m<(4k)^(3k+2), below our threshold. Also 1<alpha<k. Extreme factors give

    (m+1)/(n+k) <= alpha <= (m+k)/(n+1).

Hence n>m/(2k) if m>2k^2, and |m-alpha*n|<k^2. For fixed i,j set U=n+i,V=m+j. Then |V-alpha*U|<3k^2 and V/U<k+1 if m>6k^3. These elementary height requirements follow from the stated log threshold.

Use the local polynomial

    B(U,V)=a P(V-j)-b P(U-i)
          = A V + sum_{t=2}^k A_t V^t - sum_{t=1}^k D_t U^t,

where A=aP'(-j) is nonzero. Every coefficient is at most M=(2k)^(2k) in absolute value: the shifted products have coefficient sums of absolute values at most k^k and a,b<=k^k. There is an analytic branch V=v(U) through zero on |U|<=1/(64 M^2), with |v(U)|<=1/(8M). Indeed the fixed point map

    z -> (sum D_t U^t - sum_{t>=2} A_t z^t)/A

maps the disk |z|<=R=1/(8M) into itself, by summing each numerator series geometrically (each is at most 1/(32M)). The derivative is bounded by M R(2-R)/(1-R)^2<1/2. Iterating from zero gives the analytic solution by uniform convergence; Cauchy bounds hold up to the boundary by limits from smaller disks.

Rescale U=A^2 t, V=A w and write Bhat(t,w)=B(A^2 t,A w)/A^2. This is integral with w derivative at the origin 1. Its unique formal branch w(t) through zero has integer coefficients, by recursion on order. Analytically w(t)=v(A^2 t)/A. On |t|<=1/(64 M^4), both |A^2 t| and |A w(t)| are at most one. Consequently the coefficient of t^l in any monomial U^u V^v after this substitution is an integer bounded in absolute value by (64 M^4)^l. This is a direct univariate jet bound, replacing the larger two-variable signed-minor system.

## 2. A small integer auxiliary polynomial

Take integer h>=2k^2, set s=kh-k^2. Use monomials of total degree <=h and V-degree <=k-1. Their number is

    N=k(h+1)-k(k-1)/2,
    N-s=(k^2+3k)/2.

Require the first s coefficients of G(A^2 t,A w(t)) to vanish. This is an integer s by N matrix with entries bounded by E=(64 M^4)^s. Set J=(3NE)^(ceil(s/(N-s))+1). The (J+1)^N integer vectors in [0,J]^N have at most (2NEJ+1)^s <= (3NEJ)^s images. Because J^(N-s)>(3NE)^s, two images coincide. Their difference supplies nonzero integer G of coefficient height <=J with the required jets.

Since log E<=10 k^2 h L (log 64<=2k L), log(3N)<=log(6kh)<=3kh<=k^2 h L, and ceil(s/(N-s))+1<=2h/k+2<=7h/(3k), we obtain

    log J <= 30 k h^2 L.                          (1)

## 3. Exact integral divisibility

In the ring Z[t,w]/(t,w)^s, Bhat equals (w-w_0(t)) times a unit, where w_0 is the integer Taylor polynomial through order s-1. Indeed subtract Bhat(t,w_0) from Bhat(t,w) and factor their difference; the subtracted polynomial vanishes mod t^s and the quotient has constant term 1, hence is invertible by a finite geometric series. Apply the same subtraction to Ghat=G(A^2 t,A w), whose evaluation at w_0 vanishes mod t^s by construction. It follows that there exists an integral Q of total degree <=s-2 for which Ghat-Q Bhat has no terms of total degree <s. The order s-1 terms of Q may be dropped because Bhat has no constant term.

Substitute t=U/A^2,w=V/A and multiply by A^(2(s+k)), clearing denominators because max(h,s+k-2)<=s+k. At B(U,V)=0 we obtain

    g_ij^s divides A^(2(s+k)) G(U,V).              (2)

This holds even for primes dividing A.

## 4. Nonvanishing and size

Let G_H be the leading nonzero homogeneous part of G, and q(Z)=G_H(1,Z). This is nonzero of degree <=k-1, hence q(alpha) is nonzero. Since a alpha is integral, a^(k-1)q(alpha) is integral over Z. All conjugates alpha' have modulus alpha<k, so

    |a^(k-1) q(alpha')| <= k^(k^2) J.

The nonzero integer norm and (1) yield |q(alpha)|>=exp(-31 k^2 h^2 L). On the other hand if G(U,V)=0, division by U^H gives |q(V/U)|<=N J (k+1)^(k-1)/U. The derivative on [0,k+1] is bounded by k^2 J (k+1)^(k-1); hence

    |q(alpha)| <= (N+3k^4) J (k+1)^(k-1)/U
                <= exp(32 k h^2 L)/U.

For the last inequality use N<=2kh, log(N+3k^4)<=2kh+3k^4, h>=2k^2, k>=3. When T>100 k^2 h^2 L, U>m/(2k) makes these two bounds incompatible. Thus the integer in (2) is nonzero. Its size, from U,V<=2m and (1), is bounded by

    log |A^(2(s+k)) G(U,V)|
       <= h T + 2(s+k)log M + log N + log J + h log 2
       <= h T + 35 k h^2 L.

Here 2(s+k)log M<=4k^2(h+1)L<k h^2 L and each other overhead term is <k h^2 L. The central estimate is therefore

    s log g_ij <= h T + 35 k h^2 L
    if h>=2k^2 and T>100 k^2 h^2 L.                (3)

## 5. Full occupancy and explicit subpower errors

With h=c k^2 and the corresponding threshold, (3) implies

    log g_ij/T < (h+0.35/k)/s < 1/(k-4/(3c)),

since s/(k-4/(3c))-h=h/(3c(k-4/(3c)))>k/3>0.35/k. Each later term V divides the product of its k cross-gcds, since every prime power dividing V has an earlier owner. Thus V>m and the upper bounds on the other k-1 factors give the claimed strict lower bound. In particular c=2 gives g_ij>m^(1/(3k-2)). At this threshold that exceeds lcm(1,...,k) (which is <=k!). Every gcd therefore contains a prime power >k. A prime base cannot occur this way in two cells because the smallest power of that prime exceeding k has a unique possible multiple in each block. Thus all k^2 cells are occupied and all previously derived diagonal prime-count conditions hold.

For the subpower bound choose h=ceil(sqrt(T/(100 k^2 L)))-1. This is >=2k^2, strictly below the square root, and at least half of it. By (3),

    log g_ij <= T/k + T/(h-k) + 35 h^2 L/(h-k)
              <= T/k + 2T/h + 70 h L
              <= T/k + (40k+7/k) sqrt(T L)
              <= T/k + 41k sqrt(T L).

The lower bound follows by applying the upper bound to the other k-1 gcds in its column. For equal LCMs the same estimates bound the original coprime transport packets W_ij (TRANSPORT_SUPPORT.md): W_ij<=g_ij<=lambda W_ij for lambda=lcm(1,...,k), since valuations outside the unique maximal-power owner are at most floor(log_p k).

At k=7 and c=4 the upper gcd exponent is 1/(7-1/3)=3/20. The shifted-square argument in C33 section 3 therefore applies at T>1600*7^6 log(14) rather than T>100*7^12. This does not improve its limiting irrationality exponent. In particular this does not supply a finite primitive height ceiling or a complete original solution.

## Replay

Run python3 jet-check.py (Python 3, SymPy). The exact controls compare 1320 integer coefficients against a separate rational Newton iteration on 120 local branch instances, test integral truncated-ring division on 104 actual toy matrix kernel vectors, and check 3992 dimension/exponent inequalities. These controls are not a finite proof of the theorem; the general result is the written argument above. The C34 uniform imprimitive theorem and its dependencies are prerequisites. No separate agent review, Lean kernel receipt, historical novelty or organizer acceptance is claimed.
