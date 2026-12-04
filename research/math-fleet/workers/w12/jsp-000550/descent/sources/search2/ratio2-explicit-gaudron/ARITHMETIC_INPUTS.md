# The explicit abelian-logarithm theorem and the height of the pole

For F(y)=2F(x), use the genus-two quotient, its four rational Jacobian generators, the real pole a=2^(1/5) and D_a=[(a,5(a³−2))−O+] of HEIGHT_ENDPOINT.md. This addendum independently verifies the hypotheses and arithmetic inputs of Gaudron's fully explicit 2006 Theorem 3.1. The analytic bounds for the Faltings height, real periods, fixed logarithms and the small logarithm in the polarization metric are separate inputs. No classified integer solutions follow from this packet on its own.

## The nonperiodicity hypothesis that actually holds

The recorded full Mordell–Weil calculation has no torsion; G1,...,G4 give an integral basis, by the determinant −1 of the change to the reported full basis. Put φ:J⁷→J with coefficient row β=(n₁,...,n₄,−1,m₁,m₂), where n_i are the coefficients of D_P and m_j are the real-period coefficients. This row is primitive and is split through its fifth coordinate. Fix real logarithms of 2G₁,...,2G₄,2D_a and two real periods, and let u denote their product. Then φ(exp u)=2(D_P−D_a) and φ_*(u)=2v, where v is the short Abel integral. The point exp u is fixed independently of β. Its field of definition has degree five. Since z−5(t³−2) has zeros at the five conjugate chosen poles and (2,30) and poles 3O++3O−, we have

    Tr(D_a) = 3G4−G3.

The norm polynomial is −16(t⁵−2)(t−2); its roots are distinct and the indicated signed zeros/poles have the stated multiplicities. The trace is not divisible by five in J(Q). Thus D_a−R is nontorsion for every rational R: its trace if torsion would lie in the zero rational torsion group, making Tr(D_a)=5R. In particular φ(exp u) is never torsion.

In Gaudron's §3 set A=J⁷, n=7, g=14 and all g_i=2, k=Q(a), D=5. Take W₀=ker(dφ) of codimension t=2. Let V₀=t_A/W₀, G=V₀×A, u₀=0, and W the graph of the quotient λ:t_A→V₀. A connected algebraic subgroup of V₀×A over the algebraic closure has the form V′×B with V′ a vector subspace and B an abelian subvariety. Indeed quotienting its vector kernel yields a homomorphism from the proper B into a vector group quotient, which is zero. Consequently W+t_{G′} is proper exactly when V′+λ(t_B) is proper. The Jacobian J is geometrically simple, so the image φ(B) is either zero or J. Characteristic zero makes its differential surjective in the latter case. Thus every subgroup in hypothesis (1) has φ(B)=0. Membership m(0,exp u) in G′ would force mφ(exp u)=0, impossible for every m>0. This proves (1) for the full required finite range; (2) does not apply because t=2. Accordingly y=1, including for the two period factors with exponential zero.

Choose the rational symmetric ample bundle L_i=2Θ on each factor, with geometric h⁰=4. It is the rational Kummer bundle. This avoids assuming existence of a rational symmetric representative of a principal polarization. Use identical metrics on the seven factors. The differential dφ splits integrally on tangent modules by the coefficient −1 even after extension to a semistable model. Thus V₀ has precisely the integral tangent module of J, with quotient norm ||·||_J/||β||₂: the minimum-norm lift of w is the vector (β_i w/||β||₂²). Its normalized Arakelov degree differs by 2 log||β||₂. By Gaudron, Proposition 4.7, formula (23),

    h_check(W₀) = −h_F(J) + log(π/2) + 2 log||β||₂.

Also h_{O(1)}(m u₀)=0. In the orthogonal metric on V₀×t_A the *distance to the graph*, not just to W₀, is ||2v||_J/(sqrt(2)||β||₂), by orthogonal projection.

Choose H=0 in equation (14), so s_H=2, t_H=ρ_H=0. Writing E≥e for the parameter called e in the paper and A₀ for its integer parameter in (9), the lower bound is

    log d(u,W) ≥ −160^1664 sqrt(A₀) (log b+A₀ log E)
                     · ∏_{i=1}^7 (1+5 A₀ log(a_i)/log E).

The exponents of the seven factors are each g_i/t=1. The exponent of log b+A₀ log E is exactly one even though y=1. Equation (8) allows log b=5 max{1,h_check(W₀)}. The b-independent data must satisfy all inequalities in (9) and the preceding bounds on the polarized norms and heights. The strict field, presumed elliptic rank upper bounds, or GRH play no role.

[Primary theorem, §§3.1–3.3, formula (14), and §4.3 formula (23)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf)

## Exact duplication bound over every number field

The standard Kummer class in four projective coordinates has an irreducible quartic defining equation F_K. It is the quartic image of the irreducible principally polarized surface J. Multiplication by two is represented on it by a quadruple of homogeneous quartics with no common projective zero, as in Müller §2. Let C be the 140-dimensional space of such tuples (before imposing any conditions). Four null directions consist of independent copies of F_K in the four slots. A true duplication tuple gives a fifth independent direction. Every exact equation

    v_i δ_j(u) − v_j δ_i(u) = 0,   v=κ(2P), u=κ(P),

vanishes on these five dimensions. From 179 distinct rational inputs, reduction modulo 65537 gives 135 independent equations, attaining the maximum possible. It follows over Q that these five directions are the full kernel of the sample evaluations. A tuple satisfying all rows and nonzero at one input must therefore be the true duplication map up to a nonzero common scalar and coordinate multiples of F_K. It is valid on the entire geometric Kummer surface, not just on the sampled points.

To construct small witnesses, prune the X₂²X₄² monomial from each slot. Its coefficient is one in F_K, by the polar formula whose X₄² coefficient is X₂²−4X₁X₃. The remaining tuple stored in duplication.json has 136 integer coefficients and δ₄(0,0,0,1)=1. They can be recovered by any exact linear solver with that normalization. The checker directly evaluates them at all 358 recorded exact pairs (179 distinct), verifies the rank proof and establishes the four exact coefficient one-norms

    8177360, 28715604, 15196532, 778792385.

The samples are regenerated by rational Mumford arithmetic on the translated chart s=1/(t−3). It takes pairs of rational curve points, verifies the degree-two reduced divisor identities, duplicates by Hermite interpolation and re-expresses both divisors on the original Kummer surface. If the translated divisor polynomial is s²+d s+e, coordinates t₁,t₂ have sum 6−d/e and product 9−3d/e+1/e. Original ordinate product is (a²−abd+b²e)/e³ for translated w=bs+a. The polar formula gives the fourth coordinate. Duplicate points, chart exceptions and skipped samples need provide no coverage because the independent rank 135 itself proves sufficiency.

At every nonarchimedean place an integral quartic tuple increases the homogeneous sup norm by at most its fourth power. At every archimedean place its multiplicative extra factor is at most 778792385. The projective product formula and geometric series hence give, for every algebraic point Q,

    hhat_{2Θ}(Q)−hκ(Q) ≤ log(778792385)/3 < 7.

This bound relies only on exact arithmetic. The independent cofactor fallback in dup_bound.py proves a weaker bound by Hadamard before looking at the recovered coefficients.

## Degree-five algebraic point

pole.gp works in Q[a]/(a⁵−2) and exactly doubles D_a five times. At every stage it recovers rational-in-a Kummer coordinates, clears all rational denominators, and removes their common rational integer content. Each of the resulting four coordinates is integral over Z since a is integral. Its size at every archimedean place is bounded by summing absolute power-basis coefficients with weights (6/5)^j, since every conjugate of a has modulus 2^(1/5)<6/5. Finite contributions to this chosen representative's height are nonpositive without any assumption about the ideal generated by the coordinates. The resulting binary exponents bounding hκ(2^j D_a)/log 2 are 30,134,531,2155,8635 for j=1,...,5. Therefore

    hhat_{2Θ}(2D_a) ≤ (8635 log 2+7)/256 < 24.

The fixed log data have seven factors: the four doubles of the rational generators have canonical heights less than 14 by their separate exact bit enclosures, the doubled algebraic pole has height <24, and the two periods have zero endpoint height. Thus 24 bounds all seven arithmetic contributions. The analytic norms of the seven logarithms are additional terms in Gaudron's definition of log(a_i).

[Classical Kummer representation and quartic duplication](https://doi.org/10.1112/S1461157008000156)

Run python3 verify_dup.py and compare with verified.json. The bound.py fallback appears as dup_bound.py and reproduces dup_bound.json. For PARI/GP 2.17.2, first load ../../general/ratio2/twist4-certificate/even.gp from this folder, then separately dup_samples.gp or pole.gp. Each run must have empty stderr; compare stdout with dup_samples.txt or pole.txt respectively.
