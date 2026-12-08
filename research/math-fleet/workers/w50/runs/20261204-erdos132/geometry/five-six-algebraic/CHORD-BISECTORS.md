# Preservation of chord bisectors on an exact character chart

Let distinct pins on the unit circle be represented by characters with exponent vectors $A_i$ in a free integral lattice. Identify formal chord labels only when their exponent differences agree up to sign. Assume that the specialization realizes exactly the formal number of nonzero chord lengths. Distinct formal labels already partition the pin edges, so two edges of the same realized length have the same formal label.

If two disjoint pairs $(a,b)$ and $(c,d)$ have the same perpendicular bisector, reflection across that line sends $a$ to $b$ and $c$ to $d$. Consequently the chords $ac,db$ are equal, and so are $ad,cb$. In the exponent lattice this gives

$$
 A-C=\pm(D-B),\qquad A-D=\pm(C-B).
$$

If either equality takes its positive sign, $A+B=C+D$. Two negative signs would give $2(A-B)=0$, contradicting distinct exponent vectors. Thus the axis equality already holds identically on the formal chart. Two distinct pairs sharing one pin cannot have a common bisector, since reflection determines its partner uniquely.

For a nonzero observer on the axis with phase $t=z_i z_j$, the doubled projection of pin $z$ is $z+t/z$. Two pins have equal projection precisely when their product is $t$, by factoring the difference. The argument above proves that every listed group of projection levels stays exact whenever all six old labels stay distinct. In particular, every denominator obtained by taking the difference of two listed levels is nonzero on its intended chart. The center is treated separately.

The standalone Lean source proves the arbitrary-rank signed-lattice implication and its specialization consequence. Its hypotheses separate the two reflection equalities from the injectivity of formal chord labels after specialization.

The seven-label terminal calculation uses the three distinct projection levels on each weak axis. Only one further ambient distance is available. At least two distinct known levels therefore determine a radial coordinate over the existing joint phase field. The exact clique replay includes every such point, the center and every already calibrated observer.
