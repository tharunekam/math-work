# All rank-one arithmetic progressions on the trace-two axis

Let E be any fixed rational Fermat cubic v³−l³=Δ with Δ∈Q nonzero and origin its real point at infinity. Let G denote the variable point of this elliptic curve. Form a moving three-point strip from kG, (k−d)G, (k+d)G, where k,d are arbitrary integers and the first multiple is the old point. A third column of rational functions on E cannot give nine generically distinct positive roots with the prescribed trace three on the other axis. The result allows arbitrary rational functions, all integers k,d without coprimality, and either orientation of the shared column. More precisely a generically nondegenerate mixed-trace rational section on this base is impossible even if the roots have unrestricted real signs. Cases involving O or repetition have no nondegenerate strip. The same conclusion applies over Q(t) to the multiples of (t,1) of gap 1−t³, by pulling a putative construction back to E and clearing the common scale v(G). Individual specializations and covers other than this parameter curve are not classified.

Normalize by the old shared coordinate c; denote the normalized old lower coordinate of the proposed trace-three axis by b and the other two shared coordinates by r,s. By swapping the original axes one may use the upper coordinate throughout. Set

    D=1−b³, Z=3b(b⁶−b³+1),
    H=b⁹+3b⁶−6b³+1, K=b⁹−6b⁶+3b³+1, w=rs, z=r³+s³.
    F=Z³w³−3ZK²w²+3DZ²Kw+H³z−DK³.

As a polynomial in b, F is monic of degree 30. It vanishes for any such trace-three section. Indeed −3P for old P=(b,1) has coordinates (H/Z,K/Z) by the Fermat group law. The other two points and −3P are collinear. If q=K/Z is the third upper coordinate and w=rs, elimination of the line slope by Vieta gives

    w³−3q²w²+3Dqw+(q³−D)z−Dq³=0.

For verification, on a line l=αv+β, the symmetric functions in r,s,q are 3α²β/(1−α³), −3αβ²/(1−α³), (β³+D)/(1−α³), respectively. Substitution gives the identity, valid with repeated intersections as well. The generic line cannot have slope one, since it has three finite intersections. Its being vertical would force identical shared roots. The case b identically zero does not permit a positive specialization; in that case 3P=O and the normalized companions are inverses, hence r³+s³=1, precisely F=0 at b=0. At a regular place of r,s their monic equation forces b to be regular, as are the other lower coordinates by their cubic equations.

**A torsion specialization for d not dividing k.** Choose a real point G₀ of exact order |d| on E(R), a connected circle. Then P₀=kG₀ is nonidentity and all three marked points coincide there. The upper coordinate of a finite real point can vanish only at one of the two nonzero real flexes; its negative has nonzero upper coordinate. Thus by changing the sign of G₀ when needed we ensure that the common upper coordinate of P₀ is finite and nonzero. This also covers |d|=3 with k≡2 modulo 3. G₀ itself may have zero upper coordinate; all specializations take place on the full projective parameter curve E, not on the affine ratio chart. Hence r=s=1 and b is finite and real. The three lower coordinates specialize to the same b because real cube roots are unique. If 1−b³≠0, specialization on the smooth target elliptic curve gives 2P=3P at a finite point, impossible. The remaining value b=1 gives F=16 at w=1,z=2, again impossible.

**A rational specialization for d dividing k.** Put K₀=k/d. The nontrivial cases have |K₀|≥2. At the rational origin O on the parameter curve, upper(nG) has a simple pole for n≠0. Indeed the upper coordinate has a simple pole at O and multiplication by n has derivative n on the tangent. The ratio upper(nG)/upper(kG) specializes to k/n. This also holds for a lower coordinate used as the shared axis. Consequently at O the normalized r,s are K₀/(K₀−1),K₀/(K₀+1). They satisfy

    w=K₀²/(K₀²−1),    z=8w³−6w².

The normalized b is regular at O by monicity and its value there belongs to the residue field Q. The attached exact PARI script substitutes this z into F and computes its discriminant in b. The irreducible discriminant factors in w have degrees and multiplicities (1,9),(1,27),(1,18),(9,6),(60,1). The only factor with a real root in [1,25/24] is w−1, as verified by Sturm counts for each other factor. The degree-30 polynomial stays monic. Its number of real roots is therefore constant throughout (1,25/24]. At w=25/24 Sturm gives zero. This excludes |K₀|≥5. At |K₀|=2,3,4, exact polynomial rational-root computations at the three arguments show no rational root. This proves all remaining cases.

From this directory run the archived PARI runtime on `multiplier_boundary.gp`. The exact output is `multiplier_boundary.txt`.
