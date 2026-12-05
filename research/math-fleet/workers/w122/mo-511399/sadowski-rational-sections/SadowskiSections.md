# All rational sections giving infinitely many integral marks in Sadowski’s five-input family

Let b=12t+7, c=12t²+19t+8, and s²=d=33t²+46t+17. Christopher Sadowski found that the three coefficients (1,b,c) have five positive inputs on the positive integral Pell parameters. For this family the five known inputs are

    t,   4t+1,   (21t+13±3s)/2,   (16t²+20t+5)(144t³+276t²+157t+24).

**Theorem.** On the Pell conic, the full list of rational sections of Y²=(1+x)(1+bx)(1+cx) whose abscissa is regular at every finite parameter consists, up to Y↦−Y, of these five abscissas and −1,0. Every other fixed rational section has an integral abscissa at only finitely many positive integral Pell parameters. This result still allows a sixth input at an individual parameter, as well as inputs coming from rational points outside the specialized section group.

The five input formulas and their original construction are Sadowski’s, as reported by Andrej Dujella in the MathOverflow question. This computation classifies the sections. https://mathoverflow.net/questions/511399

## Rational rank bounds before and after the base change

Write A=bc, B=b+c+bc and C=1+b+c. The monic model in U=Ax, V=AY has cubic U³+BU²+ACU+A² and roots −b,−c,−bc. Their differences up to sign are (3t+1)(4t+1), (t+1)b² and 6(2t+1)c. These give one geometric I₄ fiber and six I₂ fibers at finite parameters. At infinity use U'=U/t⁴ and V'=V/t⁶. The minimal valuations (vΔ,vc₄)=(8,2) give an I₂* fiber. Thus χ=2. The quadratic base change at the two roots of d is unramified at all singular fibers, as the roots of d are distinct from all the finite bad parameters and infinity. The pulled-back surface has χ=4 and two copies of each singular fiber. Each surface has torsion exactly (Z/2)²: the additive identity component at infinity and its formal kernel are torsion-free in characteristic zero, and the component group there has order four.

Here are certified upper bounds on ranks over Q. For both the untwisted curve and its twist the hypotheses of the injective specialization criterion of Gusić–Tadić, Theorem 2.2, hold. The scripts factor each pair-of-differences product over Z[t], include the squarefree scalar divisors of its content, and evaluate every nonconstant squarefree divisor with either sign. None evaluates to a rational square at the stated specialization. The twisted monic roots are d times the original roots.

| Generic curve | Specialization | Numbers of signed divisor tests at its three roots | Surviving 2-descent classes | Rank upper bound |
| --- | --- | --- | --- | --- |
| Original | t=10 | 30, 120, 120 | 16 | 2 |
| Twist by d | t=9, d=3104 | 62, 248, 248 | 8 | 1 |

The rank bounds follow from full rational two-torsion. Every global Kummer class maps into the enumerated local images. Two independent implementations recover the bounds, one by exhaustive local disks, the other by exhibiting generators of the full local Kummer images and enumerating signed global squareclasses. The raw support, primes and local image certificates accompany this note. The quadratic-extension plus/minus decomposition after tensoring with Q gives rank at most 3 over Q(t,s). https://arxiv.org/abs/1409.7189

## Heights, generators and saturation

Parametrize the conic by z=(s−27)/(t−4), using

    t=4+(310−54z)/(z²−33),     s=27+z(t−4).

Let S,R,L have abscissas 0,4t+1,(21t+13+3s)/2. The companion group-law script specifies their signs by exact square roots. The points at infinity of the conic are z=±√33. The section Gram matrix after base change is

    [  3/2   −1/2   −1/2 ]
    [ −1/2    5/2    −1  ]
    [ −1/2   −1       3  ].

It is obtained from each diagonal height and the pairwise sums by computing 4 times each point. Four kills all component groups, so the height of 4P is 8+2(4P.O). On the affine z-line the integral minimal monic coordinate is (z²−33)⁴U; at z=∞ scale that coordinate by z⁻⁸. Finite pole multiplicity of the monic abscissa is twice intersection with O. These rules give the displayed rational matrix and determinant 63/8. In particular the rank is 3 and the conjugate mark contributes an independent direction.

All height-pairing entries have denominators dividing 4 by the Kodaira correction tables. If the three sections span a sublattice of index m in the full rational free lattice, m² divides 4³·63/8=504. Only 2 and 3 could divide m. The script saturate.py rules out both. For each prime ℓ it enumerates every nonzero free coefficient vector modulo ℓ and every relevant torsion translate. At good finite fibers it explicitly enumerates E(F_p) and ℓE(F_p); a class outside the latter cannot be divisible over the function field. Three fibers eliminate every candidate for each prime. Thus S,R,L and the four torsion elements give the full rational group.

Over Q(t) alone, S,R have Gram matrix with diagonal 3/4 and 5/4 and off-diagonal −1/4. Its determinant 7/8 and integrality of the fourfold height pair rule out every nontrivial index, since 14 is squarefree. The complete polynomial abscissas there are −1, 0, t, 4t+1, and the displayed quintic.

## Bounding the pole orders on the conic

At the two additive fibers, the coordinate U'/V'=t²x/Y identifies the smooth cubic V'²=U'³ with the additive group, with O mapping to zero. The images of 4S, 4R, 4L at z=±√33 are respectively

    −1/3,      1/6,      (3−z)/36.

Thus 4(iS+jR+kL+T) can meet O at either point only if k=0 and j=2i. The formula uses both Q-coordinates in Q(√33), so it gives the same condition at both conjugate points. In this remaining direction K=S+2R the normalized monic abscissa of 4K has a pole of order 4 at each point. It already has this order before the unramified base change. If i≠0, the formal group parameter of i·4K has the same valuation as that of 4K, since its linear term is i and the residue characteristic is zero. Multiplication by 4 likewise preserves the order of any section meeting O. Therefore each infinity contributes at most 2 to (iK+T).O. All other nonzero directions miss O at both infinities.

If x is regular away from the two infinities, there are no finite intersections with O. The nonnegative height corrections then give h≤8 outside the exceptional line and h≤16 on it. For the displayed Gram matrix G, the diagonal entries of its inverse are 52/63, 34/63 and 4/9. The inequality u_i²≤(G⁻¹)_ii h bounds |i|≤3, |j|≤2, |k|≤2. After the height test and identifying opposite points, this leaves 18 coefficient triples. All four torsion translates were computed for each, 72 checks in total. A rational function in z is regular on the affine conic precisely when its reduced denominator divides a power of z²−33 up to a constant, and it has no pole at z=∞. Applying these exact tests gives the seven abscissas in the theorem.

## Integral specialization

Every rational abscissa can be written f=a(t)+s b(t), with a,b in Q(t). Take their polynomial parts A₀,B₀ and choose an integer M>0 clearing all coefficients of both. For integral t,s, the value M(A₀+s B₀) is integral. Along positive Pell parameters tending to infinity, s/t tends to √33. Both proper rational remainders are O(1/t). Consequently M(f−A₀−s B₀) has a finite real limit. If f is integral infinitely often, the latter expression along that infinite subsequence is an integer converging to that limit, so it is eventually a fixed integer. A nonzero rational function on the projective conic has only finitely many zeros. Hence f−A₀−sB₀ is constant, and f is regular at every finite point. This proves the stated finiteness for each other section without a search cutoff. The usual Siegel theorem on a genus-zero affine curve with at least three points at infinity gives the same implication.

The finite calculations are exact and reproducible. This is a mathematical proof of a structural statement about Sadowski’s family. The full argument has not been formalized in Lean. For the Kodaira tables, height formula and height denominators see Schütt and Shioda, *Elliptic surfaces*, §§4, 7 and 11. https://arxiv.org/abs/0907.0298
