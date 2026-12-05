# Exact eventual differential uniformity and limiting spectra of fixed negative Mersenne powers

Fix r≥1, write D=2^r, and consider f(x)=x^(1−D) on GF(q), q=2^m, with f(0)=0. Take m>r+1. Let M=D·|GL_r(2)|, where |GL_r(2)| is the product of D−2^i for 0≤i<r. Whenever q≥(M+5)² the exact differential uniformity is

    Δ(f) = 2D       if r+1 divides m,
           2D−2     otherwise.

For the positive Mersenne power x^(2D−1), the corresponding answer is 2D−2 in every such degree. These formulas apply to both parities of m. The generic fibre maximum occurs with limiting frequency 1/M. More generally all limiting fibre frequencies are given below. These are ordinary proofs, without a Lean verification of the monodromy or point-counting steps.

Blondeau, Canteaut and Charpin supplied the original linearized-polynomial description, the reflection of restricted spectra, and exact results in small indices, including r=2. Their results already rule out uniformity four for appropriate large fixed runs. Cheng and Hu's December 2026 preprint classifies APN Mersenne powers in odd degree and uses a Singer cycle and hyperplane transvections to determine the monodromy of a related linearized cover. We use that established group method on the reciprocal pair-centre and compute the ramification of its full input splitting field. The result here concerns exact maximal fibres and their distribution.

## The linearized derivative equation

For z away from 0 and 1 let U=z²+z. The sum of the two derivative terms for the negative power has denominator U^D; its numerator is z^(D)+z. The latter is Σ_{i=0}^{r−1} U^(2^i). Consequently the folded equation for output y is the separable linearized equation

    L_y(U)=y U^D + Σ_{i=0}^{r−1} U^(2^i)=0.

The actual input equation after clearing the denominator is

    J_y(z) = L_y(z²+z) = y z^(2D)+(y+1) z^D+z=0.

For y≠0 this kernel always contains 0 and 1. Remove those two inputs unless y=1. At y=1 the equation is z^(2D)=z, so the true fibre size is exactly 2^gcd(m,r+1). At y=0 it is 2^gcd(m,r)−2. At every other output there are at most 2D−2 inputs. Since monomial scaling transports any nonzero difference to one, these statements control differential uniformity.

## The geometric group and its field of constants

Work over k(y), for k algebraically closed of characteristic two. The roots of L_y form an r-dimensional binary vector space. With V=1/U its nonzero roots give the monic degree-(D−1) polynomial cover y=Σ_{i<r} V^(D−2^i). Its pole is tame and totally ramified. A local inertia generator is a single (D−1)-cycle on nonzero vectors, called a Singer cycle.

At y=0 the finite U-roots lift uniquely by Hensel's lemma from the distinct roots of Σ_{i<r}U^(2^i). They form a hyperplane W of dimension r−1 lying in k[[y]]. The other D/2 labels form one coset. They correspond to V=0 of exact index D/2. For a polar root U the single-root completion k((1/U)) thus has degree D/2 over k((y)); it contains the whole local splitting field since every other root is U+w or w for some w∈W. The inertia group therefore fixes W pointwise and carries U to each U+w. It contains every transvection with fixed hyperplane W. A Singer cycle acts transitively on hyperplanes: every nonidentity power minus the identity is invertible, so the corresponding dual power fixes no nonzero functional. Its conjugates give all hyperplane transvections, including the elementary matrices generating GL_r(2). For r=1 the folded group is trivial. For every r the geometric folded group is GL_r(2), also the largest possible arithmetic group.

For a binary basis U₁,…,U_r, the Artin–Schreier classes U_i are independent over the full folded splitting field. Every nonzero binary sum is a nonzero root. By transitivity it has a place in the polar cluster, with a simple pole in the full local splitting field k((1/U)). No such function can be an Artin–Schreier coboundary. Hence adjoining one root z_i of z_i²+z_i=U_i for each i has geometric degree D. The full roots of J_y form a space of dimension r+1 containing the rational vector 1. The geometric group therefore has order M and equals the entire stabilizer of 1 in GL_(r+1)(2). The arithmetic group also fixes 1 and acts faithfully on this same root space, so the two groups coincide. In particular the complete input splitting field is regular over F₂, and its full splitting curve is geometrically integral over every GF(q).

## Exact genus and specialization

The cover is étale away from y=0,∞, since the linearized derivative with respect to z is identically one and all the roots are integral at other finite places. At ∞ the Artin–Schreier classes U_i are regular there and split locally, leaving tame inertia of order D−1. At 0 the D finite lifted roots specialize bijectively to GF(D); the polar roots are one coset under their addition. For one such z, the complete splitting field is the single-root completion k((p)) with p=1/z. The exact local expression is

    y = p^D(1+p^(D−1))/(1+p^D).

It has ramification index D. Its first odd exponent is 2D−1 with coefficient one, giving different exponent 2D−2. Riemann–Hurwitz for the degree-M full splitting curve gives

    2g−2 = M(1−2/D−1/(D−1)).

Removing all points above 0,1,∞ costs at most M(1+1/D+1/(D−1)). If √q≥M+5 the Hasse–Weil bound q+1−2g√q exceeds this cost, also for r=1. A point remaining over GF(q) lies in an unramified completely split fibre. All 2D roots of J_y then lie in GF(q), with y≠0,1, so exactly 2D−2 of them are true derivative inputs. Combining with the special values gives the claimed negative-power maximum.

Multiplication of the negative exponent by 2^(m−r) gives the usual run index m−r. The Blondeau–Canteaut–Charpin reflection theorem identifies the multisets of derivative sizes at outputs other than zero and one for run indices m−r and r+1 (Frobenius rotation also fixes these two output labels). Thus the positive power of index r+1 has the same generic maximum. Its two special fibres have sizes 2^gcd(m,r+1)−2 and 2^gcd(m,r), both at most 2D−2. This proves the positive formula.

## Every limiting fibre frequency

Let A be the binary linear group fixing the distinguished vector 1 in dimension r+1. For σ∈A write j=dim Fix(σ)−1. At an unramified ordinary output with Frobenius σ its fibre size is 2^(j+1)−2. Let [i choose j]₂ be a Gaussian binomial coefficient. The limiting proportion p_j of outputs of that size, for j=0,…,r, is

    p_j = Σ_{i=j}^r (−1)^(i−j) 2^((i−j)(i−j−1)/2)
                       [i choose j]₂ / (2^i |GL_i(2)|).

Indeed the expected number of i-dimensional subspaces in Fix(σ)/⟨1⟩ is 1/(2^i |GL_i(2)|). There are [r choose i]₂ choices, and their full preimages have pointwise-stabilizer probability 1/∏_{a=1}^i(2^(r+1)−2^a), by transitivity on ordered independent vectors starting with 1. Gaussian inversion gives the formula. The geometric function-field Chebotarev theorem supplies p_j q+O_r(√q) outputs of each size. The regular arithmetic group makes the proportions the same in every sequence of degrees m. The at most two exceptional output values do not affect the estimate. In particular p_r=1/M.

For r=2, the three proportions at sizes 0,2,6 are 7/12, 3/8 and 1/24. The formula for r=1 gives one half at each of sizes zero and two. The positive reflected exponent has the same limiting proportions.

## Consequences for quadratic-extension lifts

If u<v are fixed odd coefficients and the odd part of v−u is D−1 with r≥2, then the restriction of x^(u q−v) to the ground field is a Frobenius rotation of the negative power above. Its ambient differential uniformity is at least 2D−2 for every sufficiently large m, without a coprimality hypothesis on u and v. This strengthens the six-input results for those differences. Likewise a positive ground exponent with odd part 2D−1, r≥2, gives the same lower bound.

### References

* C. Blondeau, A. Canteaut, P. Charpin, [Differential properties of x ↦ x^(2^t−1)](https://arxiv.org/abs/1108.4753), IEEE Transactions on Information Theory 57 (2011), 8127–8137. See especially the reflection of the restricted spectra.
* K. Cheng and J. Hu, [On the APN property of x^(2^t−1) over F_(2^n)](https://arxiv.org/abs/2612.01066), December 2026 preprint, especially Appendices A and B for a related Singer/transvection monodromy argument.
* H. Stichtenoth, Algebraic Function Fields and Codes, second edition, for local differents, Riemann–Hurwitz, the Weil bound and geometric Chebotarev.
