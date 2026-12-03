# Limitation of global additive identities with a fixed or logarithmic number of anchors

A rank-two sum matrix M_{ij}=a_i+b_j satisfies every exact additive rectangle identity. The simultaneous constraints from a logarithmic number of rows can hold with far fewer supporting primes than the proposed lower-bound scale measured by the longer side.

P. Erdős, C. L. Stewart and R. Tijdeman, *Some Diophantine Equations with Many Solutions*, Compositio Math. 66 (1988), 37–56, Theorems 1 and 2, https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/cm_1988_66_1_37_0_0.pdf . The displayed bounds on pp. 39 and 43–44 were checked against the typeset pages.

For fixed l≥2, fixed ε>0 small, and every sufficiently large N, Theorem 1 constructs N different positive integers a_i and l different nonnegative integers b_j such that all prime divisors of all Nl sums are less than

    [((1+ε) log N / l) log((log N)/l)]^l.

The precise original theorem allows l to grow subject to an additional auxiliary-function condition, which is automatic for fixed l by taking f(x)=sqrt(log x). In particular the prime count of the complete rectangular matrix is polynomial in log N and loglog N with degree depending on l.

For any fixed 0<θ<1, Theorem 2 allows l=⌊θ log N⌋. It bounds the largest supporting prime by N^{h(θ)+ε}, with h(θ)=min_{u≥1}(1−θ log ρ(u))/u, where ρ is the Dickman function. Here h(θ)<1: at u=1 the expression is 1, and using ρ(u)=1−log u just to the right of 1 gives right derivative θ−1<0. Thus for some β(θ)<1 one can achieve at most N^{β(θ)} different supporting primes on the whole rectangular matrix. These sum matrices have positive entries, strict monotonicity after ordering both sets, all 3×3 minors zero, and every additive rectangle identity exact. Neither conclusion forces smoothness of the untested within-row or within-column pair sums.

In the special case of two fixed rows 0,1, S. Konyagin and K. Soundararajan, *Two S-unit equations with many solutions*, Theorem 2, https://arxiv.org/pdf/math/0604453 , give arbitrarily large sets S of s primes with at least exp(s^{1/16}) choices of positive a such that a and a+1 are both S-smooth. Thus a reduction to a single two-term S-unit equation cannot on its own bound the number of possible columns polynomially in the support size.

The full A-by-A clique constraint is considerably stronger than any of these rectangular configurations. This record supplies a barrier to an inference from a restricted number of common anchors, not a counterexample to the original problem.
