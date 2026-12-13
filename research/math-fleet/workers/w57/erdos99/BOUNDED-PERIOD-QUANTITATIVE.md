# Quantitative refinement of the bounded-period template count

Companion to BOUNDED-PERIOD-OBSTRUCTION.md, commit 6a629c0a2c8d5ccf1a050b021307dbf6e17de8b9. Written mathematics, not a Lean verification. We obtain a uniform explicit power saving in the error for the same bounded-period class:

    #(P intersect K) <= rho pi d^2/4
                       + O_{a,b}(d^(7/8) sqrt(log(2+d))).    (Q)

Here d>=2 is the diameter of a compact convex set K, rho is the density of the unit-separated periodic template P, and its period basis has singular values in [a,b], with a,b fixed. The constant is independent of its phase, orientation, motifs, and K. The exponent is not asserted sharp. For a single lattice, Jeong's stated O(d^(2/3)) result is stronger; (Q) retains the actual density coefficient for general multi-motif templates.

## 1. Reduce a possible positive discrepancy to a quantitative near-disk

The elementary cell estimate from the companion note gives #(P intersect K) <= rho [area(K)+pi R d+pi R^2], R=sqrt(2)b. If area(K) <= pi d^2/4-pi R d-pi R^2, this already proves (Q), including degenerate cases. Otherwise write H=pi d^2/4-area(K)=O_b(d). Let r_in,r_out be the inradius and circumradius, and L the perimeter. By Bonnesen's inequality (e.g. Encyclopedia of Mathematics, https://encyclopediaofmath.org/wiki/Bonnesen_inequality),

    pi^2(r_out-r_in)^2 <= L^2-4pi area(K) <= 4pi H,

using L<=pi d. As r_out>=d/2 and r_in<=d/2, we obtain r_in>=d/2-O_b(sqrt d). Center at an inball center. For any x in K, the inball contains the point distance r_in from its center in the direction opposite x; hence |x|+r_in<=d. It follows that after division by d the body is sandwiched between concentric disks with radii 1/2-delta and 1/2+delta, where delta=O_b(d^(-1/2)). This uses only convex geometry, not optimality of A.

## 2. Quantitative Fourier estimate by concavity

Let L be any convex body between those disks, 0<delta<1/32. Rotate the direction under consideration to the horizontal axis, and let f_L(t) be its vertical section length, zero off its projection. Put f(t)=2 sqrt(1/4-t^2) for |t|<=1/2, zero otherwise. As in the companion note, f_L is concave on its projection and unimodal; its total variation on the line is <=2 sup f_L.

Let x=1/2-|t|, and consider x>=16 delta. Set h=sqrt(delta x); then h<=x/4. For |s-t|<=h we have 1/2-|s|>=3x/4, and the enclosing disk formulas imply

    |f_L(s)-f(s)| <= C delta / sqrt(x).

Indeed the radicands for the disks of radii 1/2 +/- delta differ from 1/4-s^2 by at most 2delta, and the inner radicand is bounded below by an absolute positive multiple of x, so rationalize the difference of square roots. Also |f''(s)|<=C x^(-3/2) there, by explicit differentiation. At a differentiability point of f_L, concavity squeezes f'_L(t) between the two secant slopes on [t-h,t] and [t,t+h]. Comparison with the corresponding secants for f, and then with f'(t), gives

    |f'_L(t)-f'(t)| <= C (delta/(h sqrt(x))+h/x^(3/2))
                    <= C sqrt(delta)/x.

All constants in this section are absolute. Integrate for x>=16delta: the derivative difference on the interior has L1 norm <= C sqrt(delta) log(2/delta). Concavity rules out any singular derivative part there. On the two complementary tails, both functions have height <=C sqrt(delta) by the outer disk bound, and each tail has variation <=2 times its supremum (including a possible endpoint jump for f_L). Therefore for the distributional derivative measures,

    ||df_L-df||_TV <= C sqrt(delta) log(2/delta).           (1)

For lambda>=1, the Fourier transform of df has absolute value <=C lambda^(-1/2). Here is an elementary proof: discard the two endpoint intervals of width 1/lambda when lambda>=8. The integral of |f'| there is O(lambda^(-1/2)). On the remaining interval f' is monotone with endpoint magnitudes O(sqrt(lambda)) and total variation O(sqrt(lambda)); one integration by parts against exp(-2pi i lambda t) bounds the integral there by O(lambda^(-1/2)). For 1<=lambda<8 the total variation bound suffices.

For the original scale d body, write xi for any nonzero frequency with d|xi|>=1. Scaling, integration by parts and (1) give

    |hat(1_K)(xi)| <= (C d/|xi|)
         [sqrt(delta) log(2/delta)+(d|xi|)^(-1/2)].        (2)

When delta=0 the first term is interpreted as zero. This bound is uniform in the frequency direction. Translating the body multiplies its transform by a unit phase.

## 3. Smoothing with shrinking radius and the error bound

Use a fixed smooth nonnegative bump phi of integral one supported in the unit disk, and phi_s(x)=s^(-2) phi(x/s). Let s=d^(-1/8) sqrt(log(2+d)); for sufficiently large d it belongs to (0,1]. The smoothed majorant is 1_(K+s disk)*phi_s. The normalized body (K+s disk)/d satisfies the same disk sandwich with delta replaced by delta+s/d = O_b(d^(-1/2)). Consequently sqrt(delta+s/d) log(2/(delta+s/d))=O_b(d^(-1/4) log(2+d)). If the small delta hypothesis fails at finitely bounded d, enlarge the implicit constant using the crude cell bound.

For dual vectors xi=B^(-T)k, k in Z^2 nonzero, their lengths are comparable to |k| with constants depending on a,b. For large d all d|xi|>=1. Repeated integration by parts gives |hat(phi_s)(xi)|<=C_N (1+s|xi|)^(-N) for every fixed integer N. There are O(j) integer k with j<=|k|<j+1, j>=1, by the disjoint unit square area bound. Thus, for N>=4 and 0<s<=1,

    sum_(k!=0) |xi|^(-1) (1+s|xi|)^(-N) = O_{a,b,N}(s^(-1)),
    sum_(k!=0) |xi|^(-3/2) (1+s|xi|)^(-N) = O_{a,b,N}(s^(-1/2)).

To see these orders directly, split at j=1/s and compare the tail to an integral; the summands before decay have shell weights O(1) and O(j^(-1/2)), respectively.

Apply Poisson summation as in the companion note. The motif phase sum has absolute value <=m, and the determinant denominator converts it to <=rho<=rho*. The zero-frequency area is at most rho pi d^2/4+O(d s+s^2). Equations (2) and the shell sums bound all nonzero terms in absolute value by

    O_{a,b}(d^(3/4) log(2+d)/s + d^(1/2)/sqrt(s)).

With the selected s, d s and d^(3/4) log(2+d)/s both equal d^(7/8) sqrt(log(2+d)). The second frequency term is O(d^(9/16)) since log(2+d)>=1. This proves (Q).

## 4. Application and limits

Replace the uniform o(D) in the companion near-template count and necessary original-optimizer inequality by O_{a,b}(D^(7/8) sqrt(log(2+D))). Thus if gamma=73/10000 is the disk surplus from the external Jeong construction, q_epsilon counts original sites farther than epsilon<1/2 from P, then any sufficiently large global optimizer satisfies

    q_epsilon >= (rho*-rho) pi D^2/4 + (gamma-pi rho epsilon) D
                 - O_{a,b}(D^(7/8) sqrt(log(2+D))).

The same error rate applies to the integrated distance floor and strict comparison criterion in that note. This remains conditional on the external positive disk surplus, though (Q) itself does not need it. The constant is not numerically evaluated; no effective numerical n threshold or Lean acceptance is claimed.

The bounded-period class is essential in this proof: dual frequency spacing and motif count are controlled uniformly using a,b. A growing period may evade the estimate, and the previous local chart results do not bound a global period. No claim of exact unit triangles in unrestricted original optimizers follows. 
