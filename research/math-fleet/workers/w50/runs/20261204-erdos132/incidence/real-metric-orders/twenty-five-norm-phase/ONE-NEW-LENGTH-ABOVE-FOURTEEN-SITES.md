# Adding any one length to a fourteen-site seven-distance palette

Let H be the set of squared distances of any fourteen-point planar seven-distance set, with arbitrary scale, and let q be an additional positive squared length outside H. In every Euclidean arrangement whose squared distances are in H∪{q}, one of two specified nonmaximal levels of H has degree at most two everywhere. The choice of the surviving level depends only on q. This includes an arbitrary collection of separate planar groups sharing H∪{q}, with the degree bound holding simultaneously in every group.

Consequently any ordinary planar eight-distance set containing a fourteen-site subset on seven distances satisfies Erdős 132. The diameter is rare by the diameter-graph bound. Independently, the given nonmaximal level has at most n edges on n sites. For a one-rare eight-distance set, deleting any vertex cover of its diameter graph must leave at most thirteen sites: otherwise fourteen of the remaining sites would have at most seven distances, hence exactly seven by g(6)=13. In particular the minimum cover has size at least 4, 5 or 6 for n=17,18 or19. At n=16 the eight-distance case already forces a single diameter edge since C(16,2)=7·17+1, contradicting the cover bound. The grouped-three-through-seven theorem and the pair budget therefore prove the ordinary unrestricted Erdős 132 assertion throughout 5≤n≤16. The computations use published few-distance classifications as inputs.

The frozen fourteen-site catalogue gives four possibilities for H. For its 81 triangular-lattice models, H={1,3,4,7,9,12,13}, and the two target levels are 9 and 12. For R13 plus center, R14, or the once-punctured R15, take the chord squares at steps one and two. These two chord squares are strictly smaller than the longest chord. Every squared target already forbids three neighbors on its circle with chord squares restricted to H, as the complete Heron tests show.

If a target R admits three neighbors after q is added, their chord squares include q. From the leading cases in the Heron equation the new value q must be a root of one of the polynomials below (a,b∈H). Only factors of q are canceled, since q>0.

* Three new chords give q−3R.
* Two new chords and one a give q²−4Rq+Ra.
* One new chord and two different known squares a,b give Rq²+(ab−2R(a+b))q+R(a−b)².
* One new chord and two copies of a give Rq+a²−4Ra.

Let F_R be the product over these cases and unordered pairs. It has degree 64. If both target colours permitted three-spokes, the two degree-64 polynomials would share the same actual positive root q. The exact replay one-new-length-heron.mjs proves that their gcd is 1 in all four cases, by reduction at the prime 8191. The respective real cyclotomic integer T=2cos(2π/m) is sent to a root of its minimal polynomial, 192 (m=13), 2145 (m=14), or 2094 (m=15). Each polynomial keeps its leading coefficient and degree. Thus the characteristic-zero resultant, an algebraic integer, has nonzero reduction and is nonzero. This argument does not assume that q itself lies in a number field or has a value in the residue field.

The same computation works for the triangular palettes H augmented by 16, 19, or 21 and **one further arbitrary q**, still using the target pair 9 and 12. This recovers the stable-specialization nine-hue large-anchor exclusion by a palette argument without field assumptions on the new sites. For these larger palettes the polynomial degrees are 81.

The new eight-distance result does not classify all eight-distance sets. The ordinary theorem g(8)=19 (Amit–Claude, planar-distance-sets@78a847bf10c6e12b12b89091d19947b1f828e500, eight-distances/paper/eight-distances.tex) bounds their orders; the paper explicitly leaves uniqueness at nineteen open without additional conditions. Our eight-distance result applies when the fourteen-site seven-distance subset exists.
