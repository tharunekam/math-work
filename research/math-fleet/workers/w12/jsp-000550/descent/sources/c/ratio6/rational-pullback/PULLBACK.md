# Rational abscissae on the coefficient-six four-cover

Let $F=\mathbb Q(\theta)$ be the degree-six root field, $K$ the field of an unordered pair of roots and $D/K$ the [four-cover of root class 3](../new-partner/four-cover/FOUR_COVER.md). Let $X$ be the curve over $\mathbb Q$ in $\mathbb P(F)$ defined by

$$\beta z^2=U-V\theta.$$

Concretely, the four coefficients of $\theta^2,\theta^3,\theta^4,\theta^5$ on the left vanish. The exact $\beta$ and the change between the two presentations of the root field are in the four-cover receipt. The sextic model is monic with $N(\beta)=9$. The quotient $U/V$ takes **exactly** the same rational values on $X(\mathbb Q)$ and on $D(K)$. This equivalence applies without integral-center or LCM hypotheses.

## Descent of the common squareclass to the rationals

Infinity cannot occur on $D(K)$ since its image on $C_3$ would have ordinate squared equal to $1/\delta_3$, a nonsquare in $K$. No rational number is a branch root, since the sextic is irreducible. For a finite rational value $T$ write $\gamma_i=(T-\theta_i)/\beta_i$ inside the splitting field $L$. A $K$-point of $D$ gives a common scalar $a\in K^\times$ such that all four complementary $\gamma_i/a$ are squares in $L$. Applying Galois conjugation gives this equality of squareclasses for every quartet. Hence all six $\gamma_i$ have the same squareclass in $L$.

Choose square roots $v_i^2=\gamma_i$ in an algebraic closure. The absolute Galois group acts on their labels by its sextic permutation, and on their signs by a cocycle in $\mathbb F_2^6$. Use target-index convention, so $g(v_{g^{-1} i})=(-1)^{c(g)_i}v_i$. For $g$ fixing $L$ all six relative ratios $v_i/v_j$ are fixed. Thus $c(g)$ is a constant vector. Modulo the constant vectors, the cocycle factors through the sextic permutation group, which is $S_6$ by the factor types and primitivity proof in the [Jacobian certificate](../mask40/MASK40_EXCLUSION.md).

For $M=\mathbb F_2^6/\langle(1,1,1,1,1,1)\rangle$, the calculation gives $H^1(S_6,M)=0$. It uses the five adjacent transpositions and their involution, disjoint-commutation and adjacent-braid relators. A cocycle is specified by 25 bits. The relators impose 20 independent linear conditions. The coboundaries span a five-dimensional subspace inside their kernel. The computation uses no group-cohomology tables.

We may therefore change the signs of the six $v_i$ once and arrange that their Galois sign vector is constant for each $g$. Its common value is a quadratic character, represented by $d\in\mathbb Q^\times/\mathbb Q^{\times2}$. The elements $v_i/\sqrt d$ now permute as the six roots. The component at $\theta$ belongs to $F$, since its stabilizer fixes it. We have obtained $T-\theta=d\beta h^2$ with $h\in F$. This gives $[h]\in X(\mathbb Q)$. Conversely projecting any $[h]\in X(\mathbb Q)$ into the complementary quartic algebra gives a point of $D(K)$ with exactly the same abscissa.

## Genus and abelian varieties

Over a split field, the equations are $\beta_i z_i^2=U-V\theta_i$. The five ratios $(T-\theta_i)/(T-\theta_6)$ are independent modulo squares in the geometric rational function field, by their valuations at the first five roots. The degree of the connected cover of the line is 32. At each of the six distinct branch points the ramification index is two, with sixteen points above it. The equations are smooth: at a branch value at most one coordinate vanishes and the corresponding linear form has a simple zero. Elsewhere the cover is étale. Riemann–Hurwitz gives genus 17.

Write $C$ for the signed genus-two curve $W^2=H(T)$. For each complementary quartet $I$, the coordinate product gives a genus-one quotient with ordinate squared equal to $\prod_{i\in I}(T-\theta_i)/\prod_{i\in I}\beta_i$. This is the corresponding conjugate of $C_3$, by $\prod_{i\in I}\beta_i=9/\delta_I$ with $\delta_I$ the omitted two-root product. The full six-coordinate product gives $C$. On invariant differentials the fifteen quartet pullbacks carry fifteen different characters of the geometric sign group; the full product supplies two independent differentials of the distinct six-coordinate character. They fill all seventeen dimensions. The maps are conjugation-compatible. Their pushforwards therefore give a rational isogeny between $\operatorname{Jac}(X)$ and $\operatorname{Jac}(C)\times\operatorname{Res}_{K/\mathbb Q}(E_3)$. In particular

$$\operatorname{rank}\operatorname{Jac}(X)(\mathbb Q)=6+\operatorname{rank}E_3(K).$$

A classical Chabauty rank inequality on $X$ would require the elliptic rank to be at most ten. The rank and the required annihilating differentials remain to be determined. A rational base point is unnecessary to define a map to the Jacobian here: use $P\mapsto16[P]-\mathcal O_X(1)$, since the four-quadrics complete intersection has degree sixteen.

## Complete one-place test for the rational pullback

At the six exceptional primes $2,3,5,7,71,2141$, the four-cover receipt already verifies that $c_p/\beta$ is a square in **all six** coordinates of the local sextic algebra, with $c_p=5,3,1,1,1,1$. The corresponding infinity fiber therefore supplies an $X(\mathbb Q_p)$-point. At the real place both real conjugates of $\beta$ are positive and the remaining factors are complex.

At each other prime the six roots remain distinct and $\beta$ is a unit. The same equations give geometrically connected smooth genus-17 reduction, by the argument above in odd characteristic. For $p>1156=4\cdot17^2$, the Weil bound supplies a residue point. The verifier handles the 186 remaining good primes individually. For a finite residue abscissa it checks that $(T-\theta_i)/(c\beta_i)$ is square or zero in each residue factor for a single scalar $c$. For infinity it tests $1/(c\beta_i)$. A rational nonsquare unit remains nonsquare in exactly the odd-degree factors, so testing the two base-field scalar squareclasses suffices. The receipt lists a witness for every prime and reports zero exceptions. Hensel lifting applies at every such smooth point.

Consequently $X$ has a point over every completion of $\mathbb Q$. Its rational points, and the disjoint positive integer directions among them, remain undetermined.

## Replay

Run the following in this directory with Python 3 and PARI/GP 2.17.2. Require exit zero, empty stderr, and the stated byte comparisons.

    sha256sum -c PULLBACK_SHA256SUMS
    sha256sum -c PULLBACK_DEPENDENCIES.sha256
    python3 cohomology.py | cmp - cohomology.json
    gp -fq -s 320M ../../next-ratio/fields.gp local_genus17.gp > /tmp/c6-x17.out
    cmp /tmp/c6-x17.out local_genus17.txt
