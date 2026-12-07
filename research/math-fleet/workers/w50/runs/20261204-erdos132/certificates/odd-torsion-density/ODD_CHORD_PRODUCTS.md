# Positive squared chords of odd regular polygons

Let A be the set of the positive squared chord lengths of a regular q-gon of radius one, with q odd. For a,b,c,d in A, equality ab=cd implies equality of the two unordered pairs with repetitions. In particular, if a scale s is different from one, then A and sA have at most one common member. The same uniqueness holds for the unsquared positive lengths, by squaring. As soon as q≥5 this upper bound is attainable by choosing any ratio of two different chord lengths.

## Proof

Write a=2−ζⁱ−ζ⁻ⁱ. The cyclotomic automorphism σ sending ζ to ζ² exists for every odd q. It sends a to a(4−a). Apply σ to ab=cd and cancel ab=cd≠0. Then (4−a)(4−b)=(4−c)(4−d), so a+b=c+d. Both unordered pairs are the two roots, with multiplicity, of the same monic quadratic. If s·u=x and s·v=y, then xv=yu. Equality of the unordered pairs forces x=y or x=u. The second equality forces s=1.

## Effect on the Erdős 132 budget

Suppose B marks j sites of one odd regular grid. Let ℓ be the number of its positive old chord values, R the number of rare distances in the ambient set, and g the number of occupied noncentral dihedral classes, including the old grid. Put u=g−1. Within one nonunit ordinary rotation coset its distances come from a scaling by the squared radius. At most one positive old value is shared. Within the conjugate coset the same scaling occurs. The across-conjugates comparison can cost four further old values; comparison against the old grid can cost four more. Each additional dihedral class therefore costs at most nine. Every two different additional classes cost at most eight after simultaneous conjugation identifies their four comparisons in pairs. For any surviving old distance, the only possible edges join two points on the unit circle or the center and a point on the distance's own circle. Their combined multiplicity is at most the population, since each unit point has at most two unit neighbors and the two vertex sets are disjoint. Unit distance is absent from an odd regular polygon's chords. Thus

ℓ ≤ R + 9u + 8 binom(u,2) = R + (g−1)(4g+1).

The previous budget used 4g+2 in place of 4g+1. Squared lengths preserve all distance multiplicities. The argument also applies to a translated, rotated or uniformly scaled regular grid after applying its inverse similarity to the whole ambient set.

## Exact finite replay

Independent integer polynomial reductions modulo each cyclotomic polynomial Φ_q for the 75 odd orders 3 through 151 produced 73,150 different unordered products summed by order and 140,600 nonidentity ordered ratios summed by order. The product checks were evaluated in the host; the Python program records the standalone replay and the JSON records the exact counts by order. No floating-point equality test enters the calculation. These are finite checks of the ordinary proof. The Lean declarations require a separate stock checker receipt. This is progress on the regular-grid case of the still-open unrestricted problem.
