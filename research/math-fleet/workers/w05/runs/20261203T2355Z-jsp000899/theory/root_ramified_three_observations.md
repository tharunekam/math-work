# Further prime-three checks by the root reviewer

These are supporting deductions for the open JSP-000899 investigation. They are not a proof of the unrestricted conjecture or a Lean certificate.

## The nine-site largest class at n=24 is excluded

Use the notation and normalization of `../gaussian_rectangles/ramified_three_20_23.md`. The remaining largest-class case a=9 has five internal and six cross-class squared lengths. The incidence capacity of its 36 base pairs is 72. Its nine internal pins supply at least 9(8−5)=27 incidences, and its fifteen external pins at least 15(9−6)=45. Equality follows. Every internal pin therefore sees all five internal lengths, including the diameter of this nine-site class. Each site is an exposed hull vertex, by the disk-tangent argument already proved in the ramified-three note.

Erdős and Fishburn's published theorem says that a convex nine-site set with exactly five distances consists of nine vertices of a regular decagon or regular eleven-gon. The root reviewer checked the theorem in the publisher's abstract: *Convex nonagons with five intervertex distances*, Geometriae Dedicata 60 (1996), 317–332, DOI [10.1007/BF00147368](https://doi.org/10.1007/BF00147368). The unrelated DOI ending 365 belongs to a different article and must not be used.

Deleting at most two vertices from either polygon leaves three consecutive vertices. Their two-step/one-step squared chord ratio is 2+2cos(2π/m), for m=10 or 11. At m=10 it is (5+sqrt(5))/2. At m=11, α=2cos(2π/11) satisfies the monic polynomial α^5+α^4−4α^3−3α^2+3α+1=0; neither possible rational root ±1 satisfies this polynomial. Both ratios are irrational, whereas ratios of squared lengths of K=Q(sqrt(-3)) points are rational. This excludes a=9.

Consequently the only remaining n=24 field case is the balanced partition 8+8+8 with five internal and six cross-class values. Every eight-site class must have internal equal-length-pair incidence count at most 24. The known eight-site five-distance lattice example has count 26 and therefore cannot occur as such a class. A bounded search does not establish the same lower bound for all field-coordinate shapes.

## Valuation parity restricts bisector witnesses

Let π=sqrt(-3), let y−z=π^t u with u a π-adic unit, and let p be equidistant from y and z. Translate z to zero and put w=p−z. Squared-norm expansion gives

\[
 w\overline{\pi^t u}+\overline w\,\pi^t u=\pi^t\overline{\pi^t}\,u\overline u.
\]

Since conjugation sends π to −π, division by π^t yields

\[
 (-1)^t w\overline u+\overline w u=(-1)^t\pi^t u\overline u.
\]

For t≥1, reduction modulo π uses the identity action of conjugation on F3. Thus

\[
 ((-1)^t+1)\widetilde w\widetilde u=0.
\]

If t is even, this forces w into the residue class of z. In particular a pin outside that residue class cannot witness an isosceles triangle whose same-class base difference has even positive π-valuation. An odd valuation gives no further first-residue restriction. For t=0 the equation instead gives 2 w-tilde u-tilde=u-tilde squared, so a pin equidistant from base endpoints in different classes must lie in the third residue class.

Equivalently, for an integral difference in K, the parity of t is the parity of the ordinary 3-adic valuation of its rational integer squared norm. This constraint is available for filtering the remaining eight-site shapes; no assertion that it alone eliminates them is made.
