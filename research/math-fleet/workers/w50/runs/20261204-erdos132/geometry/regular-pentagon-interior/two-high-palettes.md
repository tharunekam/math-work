# Two different all-fresh spoke sets of a regular pentagon

In a planar eight-distance set with five unit regular-pentagon pins, suppose two nonaxial observers each see five new distances, and the two five-element sets differ. Then the whole configuration has at most seven sites.

Work with squared spokes. For an observer of squared radius t they have the form dⱼ=1+t−2√t cos(θ−2πj/5). The sums of nonconstant fifth-root characters of exponents 1 through 4 vanish. Consequently the first four *mean* power sums are
    1+t,
    1+4t+t²,
    1+9t+9t²+t³,
    1+16t+36t²+16t³+t⁴.
This also follows by multiplying the Laurent expression 1+t−wζ⁻ʲ−conj(w)ζʲ and retaining its constant term. There are only six new lengths available beyond the two original chord lengths, so the two five-element sets share four values. Write x and y for the respective exceptional values, t and s for the squared radii, S=t+s and D=t−s. The first mean identity gives x−y=5D, so D≠0. Taking the difference of the second power sums gives x+y=S+4. The third identity, after substituting x=(S+4+5D)/2, y=(S+4−5D)/2, gives S=2D²+1. The fourth yields 20D²=4. Thus S=7/5 and the two squared radii are (7±√5)/10.

For either observer take its exceptional spoke to the first pin and reflect as necessary. Its horizontal coordinate in unit Euclidean coordinates is (1+t−x)/2 and its squared norm is t. In the doubled pentagonal frame, after multiplying coordinates by ten, the two resulting points are (−14−8g,−2+6g) and (−6+8g,6+2g), g=2cos(2π/5). Direct substitution checks the radius and exceptional spoke, and the other sign of the vertical coordinate merely reflects the pin set. The old chords plus both five-spoke sets give eight distinct fixed elements of Q(g). This determines the whole palette, independent of the relative angle chosen by the two observers: individual rotation or reflection of either representative by a pentagon symmetry preserves its full set of five spoke lengths.

Every extra site has an ordered triple of these eight squared lengths at the first three noncollinear pins, which determines its coordinates. Exact Cramer's rule and all five radial checks over Q(g) leave only twenty additional candidates. Their fixed-palette mutual-distance graph has clique number two. Thus at most seven sites can occur, even if the two prescribed observers are no longer required in the final clique enumeration. Run `node two-high-palettes.js`, source 107a1e180c1496d3e7dc76ac952bcc4fcaa7be73.

For a remaining one-rare regular-pentagon board at order at least seventeen, all five-fresh observers therefore share the same five squared lengths. They have the same radius by the first mean identity and occupy at most five sites by the six-concyclic theorem.
