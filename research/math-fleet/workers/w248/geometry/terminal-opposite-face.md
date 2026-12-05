# A local obstruction to a terminal reversal at every principal level

Let F and P be the last and preceding projective spheres, with f=|F|, p=|P|. Assume n>2 and diameter at least two. Partition F into A={x∈F:xs∈F} and B=F∖A. In the true projective marking s is involutive and t is the positive translation.

Let I count the ordered translating incidences x→xt^ε, with x∈A, ε=±1 and xt^ε∈F. Such a high has both a horizontal rotation and a horizontal translation. Let J count ordered pairs (x,e) with x∈A and e=t^±1 for which the six vertices

    x,   xe,   xes,   xese,   xeses,   xs

have heights D,D−1,D,D,D−1,D respectively. These are the consecutive vertices of a native six-face, because (es)³=1 for either sign. This is a local opposite-edge pattern with one horizontal rotation and one horizontal translation. Then

    2(f−p) ≤ 2I+J.

Consequently any projective terminal reversal must have a mixed horizontal contact at a single terminal vertex or the indicated opposite horizontal contacts on a native face. No hypotheses on density, component size, level parity or lifting enter this statement.

Indeed E=Bs⊂P has |B| points. Put O=P∖E. Every vertex in O has at most two F-neighbors since it needs a predecessor outside F; its rotation neighbor cannot belong to F. Write a_E,a_O,b_O for the ordered translating incidences A→E,A→O,B→O, respectively. Then a_E+a_O+I=2|A|, and a_O+b_O≤2|O|. It remains to control a_E.

For such a contact set y=xe∈E, z=ys∈B, w=ze, v=ws=xs e⁻¹. Suppose first v∈F. Then the contact (xs,e⁻¹) contributes to I, and the map of ordered pairs (x,e)↦(xs,e⁻¹) is injective. If v is not in F it lies in P since it is adjacent to xs∈F. Since w is adjacent to z it lies in F or P. If w∈F the original contact contributes to J. Otherwise w∈P and its rotation mate v∈P, so w∈O. The B→O incidence (z,e) determines x=z s e⁻¹, proving injectivity in this remaining case. Thus a_E≤I+J+b_O. Substituting in the preceding two counts yields the claimed inequality.

The accompanying odd-level census enumerates the actual matrices and the full signed marking before taking the shorter of the two signed lifts to measure projective distance. Through every odd modulus 3,…,151, all 75 terminal checks satisfy the inequality, no terminal opposite face was found, and mixed terminal corners occurred at nine levels. Opposite faces occur at earlier ranks already at level 7, so the search result is specifically a terminal observation. It is not a theorem excluding every such terminal face.

For comparison, odd-theta-terminal.md gives an absolute positive-density requirement for true terminal *translation* contacts independently of the terminal mass, and rotation-sparse-tail.md controls the *rotation* contacts at an arbitrary polynomially small upper cutoff. The present local face alternative is independent of those expansion arguments and its explicit deficit bound may be used even at positive mass density.
