# Neutral equilibrium stress and the full second-order acceleration test

2026-12-08, w57 generation 2. Written mathematics, not Lean-verified or independently reviewed. Extends PINNED-CONTACT-STRESS-AND-BENDING.md, Section 3, by allowing independent second-order acceleration of every original site rather than only a scalar dilation correction. This is a finite linear feasibility test for a given weak first-order motion. No global-optimality assumption on a smaller hereditary core is needed.

## 1. Exact strict second-order criterion

Let X be a finite labeled one-separated planar local diameter minimizer with diameter D>1. Let U and T denote its unordered unit and diameter pairs. These families are disjoint. For an oriented representative e=(x,y), set z_e=y-x, d_e=|z_e|, and

    L_e(a) = z_e dot (a_y-a_x)/d_e^2,
    Q_e(v) = |v_y-v_x|^2/d_e^2.

Changing orientation changes neither expression. Let v be any velocity with L_e(v)>=0 on U and L_e(v)<=0 on T. Write U0,T0 for the respective zero rows and s_e=+1 on U0, -1 on T0.

Consider the finite strict linear system in independent acceleration vectors a_x:

    s_e (L_e(a)+Q_e(v)) > 0      (e in U0 union T0).        (1)

If (1) is feasible, x(t)=x+t v_x+(t^2/2)a_x, t>0, is an explicit diameter-shortening deformation for every sufficiently small t. Indeed, its pairwise squared lengths divided by the old squared lengths expand as

    1+2t L_e(v)+t^2(L_e(a)+Q_e(v))+O(t^3).

The neutral active rows get their strict desired sign from (1), the other active rows from the first derivative, and all inactive inequalities from finite strict slack. Thus the new separation is at least one and all pair distances are strictly below D. In a global optimizer with attained separation one, normalization to exactly one can only decrease the diameter further. For a local minimizer this argument already gives a contradiction with local minimality in the one-separated class.

Here is the exact alternative to (1), with no geometric regularity assumption: there exists a nonzero family of weights lambda_e>=0 on the neutral rows such that

    sum_e lambda_e s_e L_e = 0    as a linear functional,       (2)
    sum_e lambda_e s_e Q_e(v) <= 0.                            (3)

Proof: write M a for the vector with entries s_e L_e(a) and b for the entries s_e Q_e(v). If the affine subspace b+im M misses the open positive orthant, finite-dimensional convex separation provides a nonzero linear functional lambda with supremum on that subspace at most its infimum on the open orthant. Finiteness of the latter infimum implies lambda>=0 coordinatewise and the infimum is zero. Boundedness on the affine subspace implies lambda^T M=0 and lambda^T b<=0. Conversely multiplying (1) by such weights contradicts (2)-(3). If there are no neutral rows, (1) is vacuous and no nonzero certificate exists.

At a local minimizer every weak v therefore has a certificate (2)-(3). Testing (2) on a_x=x gives sum_U0 lambda=sum_T0 lambda because L_e(x)=1. Both sums are positive, since the weights are nonnegative and not all zero. Divide by this common value, so each side is a probability distribution. This is a normalized equilibrium stress: the vector contributions at the two ends of e are opposite and proportional to s_e lambda_e z_e/d_e^2. The stress can depend on v; positivity on every contact is NOT claimed.

## 2. Angular mean and variance must be matched by the same equilibrium stress

Let J be counterclockwise rotation by pi/2. For a neutral pair define alpha_e by v_y-v_x=alpha_e J z_e; it is independent of orientation. Then Q_e(v)=alpha_e^2. Apply (2) to a_x=Jv_x. Since J(v_y-v_x)=-alpha_e z_e, L_e(Jv)=-alpha_e. Thus the *same* normalized stress satisfies

    E_U alpha = E_T alpha,     E_U alpha^2 <= E_T alpha^2.

Equivalently Var_U(alpha)<=Var_T(alpha). Subtracting any infinitesimal global rotation shifts all alpha by the same constant and changes neither this inequality nor the feasibility obstruction. The equality of means is not an independent arbitrary choice of weights; it is enforced by spatial equilibrium at the sites.

In particular if T0 has a single angular rate c, every unit edge in the support of this certificate must have rate c. This does not imply that every neutral unit edge has rate c. On a minimum hereditary core the stronger prior strict-slack partition lemma excludes a nonrigid weak motion with all neutral diameter rates equal; the present stress lemma does not use that reduction.

## 3. Endpoint-only stress obstruction (including the previously unresolved endpoint equality)

Suppose T0 is nonempty and its least and greatest angular rates are l<h. If no neutral unit rate lies strictly inside (l,h), then any certificate (2)-(3) is supported entirely on rows whose angular rates equal l or h.

Indeed take f(a)=(a-l)(a-h). By equality of the masses and first moments,

    E_U f(alpha)-E_T f(alpha)=E_U alpha^2-E_T alpha^2<=0.

Every unit summand is nonnegative and every diameter summand nonpositive, so both expectations are zero. Nonnegative probabilities then assign zero mass to every row with f(alpha) nonzero. Also the total normalized unit and diameter weights at rate h agree, since the common mean is l+(h-l) times that weight; the same holds at l.

Consequently, for a given weak motion satisfying the no-interior-rate hypothesis, it suffices to test the *linear equilibrium problem on just the endpoint-rate rows*: nonnegative weights on those rows, each side of mass one, satisfying (2). If no such weights exist, no certificate (2)-(3) exists, so (1) is feasible and the explicit quadratic deformation strictly shortens the diameter. Conversely if endpoint-only normalized equilibrium weights exist they satisfy (3) with equality by the common mean, and block this particular strict quadratic test. This is strictly more discriminating than checking only whether a unit rate belongs to the closed diameter-rate interval: spatial balance may fail even if a unit rate equals an endpoint. It also specifies the degeneracy that still requires higher-order or global comparison.

## 4. Scope and use toward Erdős 99

These results apply directly to the original optimizer, and also to the original-coordinate minimum hereditary local core from MINIMAL-CORE-PARALLEL-CUTS.md. They provide an exact dual criterion for any proposed collective rhombic-track velocity, without assuming consistent lattice phases, arithmetic denominators, or that the extracted core is globally optimal at its own cardinality. To exploit it one must actually construct a nonrigid weak velocity and exclude equilibrium on the relevant rows. The near-unit triangle packing does not yet supply such a motion, and neither the nonunit matching nor the universal exact triangle theorem has been proved. This note is ordinary mathematics, not a Lean source or official submission.
