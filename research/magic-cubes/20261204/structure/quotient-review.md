# Independent audit of a reflected-chord completion

Let a,b,c,d be the positive roots in a two-by-two core with a³+d³=b³+c³. Normalize by (b+c)/2 to write a=t−x, d=t+x, b=1−y, c=1+y. Put u=t³, z=x/t. The cubic relation is exactly y²=u z²+(u−1)/3. Positivity gives t>0 and |y|,|z|<1. The resulting bounds are 1/4<u<4. The case u=1 would give y=±z and repeated core entries.

On the fixed horizontal gap cubic, join (a,b) to (−d,−c). On the vertical gap cubic, join (a,c) to (−d,−b). Both slopes are (b+c)/(a+d)=1/t. Their intercepts are z−y and z+y. Substitution into Y³−X³=D and the sum of the roots of the resulting cubic gives third intersections (G,I) and (E,F), with

    E/t = [−(1+2u)z−3y]/(1−u)
    G/t = [−(1+2u)z+3y]/(1−u)
    F   = [−3uz−(2+u)y]/(1−u)
    I   = [−3uz+(2+u)y]/(1−u).

The arrangement of the constructed roots is ((a,b,E),(c,d,F),(G,I,J)). Let N=E³+G³−a³. Setting p=−(1+2u)z/(1−u) gives

    N/t³ = 2p³ + 54p y²/(1−u)² − (1−z)³
          = A z³ − 3z² + B z − 1,
    A = −(17u³+129u²+69u+1)/(1−u)³,
    B = 3(u²+10u+7)/(1−u)².

A rational point v³=A z³−3z²+Bz−1 lifts only if u=t³ and y²=u z²+(u−1)/3 is a rational square. The ninth root is J=t v. At a lift one must check the nine roots separately for distinctness. Neither finding points on the quotient nor constructing this family exhausts all completions of all additive grids.

Each third point (E,F) can be replaced by (−F,−E), independently of replacing (G,I) by (−I,−G). The four choices are related by permuting the rows or columns of the seed. Swapping seed columns and renormalizing gives (t,z,y)↦(1/t,y,z). Direct substitution gives E′=−F/t, G′=I/t, so in the original coordinates this toggles only the first reflected pair. Swapping both seed rows and columns gives (t,z,y)↦(t,−z,−y), toggling both pairs. These symmetries concern these particular chords.

For the displayed choice all eight roots are positive exactly when the positive core also satisfies 1/4<u<1 and z<0. Indeed, F,I>0 require z(u−1)>0 and 3u|z|>(u+2)|y|. That last bound also implies (1+2u)|z|>3|y| for E,G, since (1+2u)(u+2)−9u=2(u−1)². Squaring the stronger bound and substituting for y² gives (u−1)[u(u−4)z²+(u+2)²/3]<0. The bracket is strictly positive for |z|<1 because it equals 4(u−1)²/3 at |z|=1. Thus u<1 and z<0 are also sufficient. In that range set w=√((1−u)/(3u)). Then 0<w<1 and s=−z≥w>w². Hence 3us>1−u and (E+G)/(2t)=(1+2u)s/(1−u)>1+s=a/t. Strict convexity gives N>0. Exact positivity is therefore automatic on the reduced domain.

The projective quotient with O=(0,−1) as origin has G=third(O,O), encoding the common divisor class of a line. Three collinear points sum to G. Thus third(Q,G)=−Q and third(O,−Q)=Q+G, even though O need not be a flex. For good reduction the group law commutes with reduction. Marking a lost affine point as locally admissible is conservative. After multiplying the cubic polynomial by (1−u)³ its discriminant is

    −1728(u−1)³(2u+1)²
    ·(u⁷+17u⁶+147u⁵+865u⁴+2876u³+3390u²+1429u+23).

This is nonzero on the real positive-core domain.

The separate checker projective_quotient_audit.cpp computes chords on the full projective cubic by polarizing its ternary equation. For distinct P,Q, a representative of the third point is (∇F(Q)·P)P−(∇F(P)·Q)Q. For a tangent at P take an independent tangent-line direction Q. The third point is F(Q)P−(∇F(Q)·P)Q. Every resulting point is checked on the cubic. This audit tested 5,224,740 admissibility bits for all 70 primes, good parameter residues and sections ±1 through ±30 used in the original quotient sieve. It found no false local rejection and 122,073 conservative extra admissions. There were 4,161 projective points at infinity in the tested set.

## The 2019 claimed disproof

Ibrahim and Salman, “Some Properties of Magic Squares of Distinct Squares and Cubes,” Al-Mustansiriyah Journal of Science 30 (2019), Theorem 4 p.63, use n(n²+1)/2 from their own p.61 definition with inputs 1,…,n². Arbitrary cubic entries do not have that total. They assume the sum is 4 modulo 9, although any triple of cubes avoids both 4 and 5. They also pass from n(n²+1)/2 ≡ 4 modulo 9 to n³+n−72=0. For the odd order n=7 the former congruence holds but the latter polynomial equals 278. Their Figure 5 has eight cube entries and has actual common sum 241801435 ≡ 1 modulo 9. The cyclic Latin array of the cubes 1³,2³,3³ has nine positive cubic entries counting repetitions and common sum 36. These show the defect in the generic constant premise. Neither array has nine distinct cubes.

Primary journal source: https://doi.org/10.23851/mjs.v30i3.664

## The degree-two exclusion

Reviewed the proof in algebra/conic_exclusion.md against Reznick, arXiv:2002.00888, Theorems 1.1, 4.3–4.4 and 5.4–5.5. A nonproportional honest seed spans the full three-dimensional space of binary quadratics: a pencil would contradict independence of distinct cubes of four binary linear directions. Thus its plane conic is genuine, giving a rational residual line in the Fermat cubic plane section. The type is consequently real and rational before applying Reznick’s census. The surviving partitions and sign orientations give four closure conditions. Independent transcription of Reznick’s original complex-coordinate forms in conic_check.py verified four equal-sum identities and each of the odd and endpoint coefficients appearing in their contradiction. The result excludes a positive distinct specialization on a common homogeneous degree-at-most-two rational parametrization. Higher-degree curves and individual points remain open.
