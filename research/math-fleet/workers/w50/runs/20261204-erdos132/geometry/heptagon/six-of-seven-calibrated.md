# Six vertices of a regular heptagon with a calibrated additional site

Let six of the seven vertices of a regular heptagon belong to a planar set determining at most eight positive distances. Suppose these are the only six sites on its circle. Normalize the circle to unit radius. Call a noncentral off-circle site *calibrated* if at least two of its six spokes have lengths among the three old heptagon chords, or if at least one spoke is old and two spokes are equal. An old label always means the square of one of the three positive chord lengths. If there is any calibrated site, the set has **at most sixteen sites**.

| Number of known labels after selecting the calibrated site | Initial sites | Distinct known palettes | Maximum added sites counted by the exact search | Further axial allowance |
|---|---:|---:|---:|---:|
| 5 | 15 | 15 | 2 off the omitted vertex's axis | 8 |
| 6 | 126 | 21 | 3 in total | 0 |
| 7 | 120 | 60 | 3 in total | 0 |

The counts in the third column following the initial sites distinguish palettes as actual sets, allowing several seeds to give the same palette. Each search includes the chosen seed. If the separate four-collinear bound in the order-seventeen failure is used, the first row permits only twelve sites. The elementary axial allowance of eight already excludes seventeen.

## Exhausting the coordinates

Use split complex coordinates $(X,Y)=(z,\bar z)$, with squared distance $(X-X')(Y-Y')$. Set the missing vertex to 1 and use the six nontrivial seventh roots as pins. The old squared lengths are $2-\zeta^j-\zeta^{-j}$, $j=1,2,3$. For a seed with two old spokes, intersect its two prescribed circles. In the [two-circle formula for regular heptagons](../seven-low-regular-hosts.md), put $\Delta=|P-Q|^2$ and let $R,S$ be its two prescribed squared distances. Then $\eta$ solves
$$\eta^2-(\Delta+R-S)\eta+\Delta R=0.$$
The two coordinates are $P_X+(Q_X-P_X)\eta/\Delta$ and $P_Y+(Q_Y-P_Y)(\Delta+R-S-\eta)/\Delta$. For a seed with a repeated spoke, the site is on one of the seven pin-bisector axes. Its signed radius $t$ satisfies $t^2-Tt+1-R=0$, where $T$ is twice the projection of the pin on the unit axis and $R$ is a known squared label. Enumerate both roots and all six actual pins. Remove the original circle and center from the initial seed list.

Freeze the seed's full set $K$ of old and freshly determined squared labels. Write $m=8-|K|$. An off-axis point has six distinct spokes, hence at most $m$ unknown. Among any fixed $m+3$ pins there must be three known spokes. For each triple in that fixed prefix and each assignment from $K$, subtraction of the three circle equations gives two linear equations in $X,Y$; their determinant is nonzero because the pins are noncollinear. Retain only solutions satisfying the original radial equation and the global pin palette bound. This construction allows repeated known labels too.

Any axial site seeing a known label is supplied by the same signed-radius quadratic, now with $R\in K$. The center is directly registered. A noncentral site on an axis sees at least three different spokes. Indeed reflection pairs the full regular heptagon into a fixed vertex and three pairs. Removing the fixed vertex leaves three distinct projections, and removing a member of a pair leaves four. When $|K|\ge6$ every axial site therefore sees a known label. When $|K|=5$ the only axis with a possible zero-known site passes through the missing vertex. Set aside that entire line, including its center, while counting the other sites. For each fixed seed the search tests that every pin spoke, seed distance, and pair of additional sites extends the known palette by at most $m$ labels in all. Every physically possible finite selection occurs in a search branch.

Nine collinear sites would already exhaust the eight allowable positive distances from the smallest site on the line. After translating that site to zero the resulting nonnegative set is closed under positive differences. Subtract its least positive element repeatedly: all elements are multiples of that least element and every multiple up to the maximum occurs. Hence the nine sites form an arithmetic progression, and every ratio of two distances in the full set is rational. The heptagon has chord ratio $2\cos(\pi/7)$, an algebraic integer strictly between 1 and 2, hence irrational. Thus at most eight sites lie on the omitted axis.

## The finite-field certificate

The [checker](six-of-seven-calibrated.mjs) works over $\mathbb F_{p^4}$, with
$$p=14\cdot329\,(2^{1279}-1)+1.$$
It checks that 1279 is prime, verifies the Lucas–Lehmer certificate for $2^{1279}-1$, and verifies the base-2 Pocklington congruence and gcd for $p$. The known prime factor exceeds $\sqrt p$. A primitive 14th root is checked directly. As $p\equiv3\bmod4$, $\mathbb F_{p^2}=\mathbb F_p[i]$ with $i^2=-1$. Choose a quadratic nonresidue of $\mathbb F_{p^2}$ by testing its norm and adjoin its square root. Every seed is over the first quadratic extension of the split cyclotomic field. Every further axial candidate needs at most a further quadratic extension. The code checks the square of every enumerated square root.

Here the modular maximum does bound the real population. In the full cyclotomic field of degree 6 the chord squares and their conjugates have absolute value at most 4. For a two-circle seed use common denominator $d=\Delta$ for its two coordinates. At every embedding $|\eta|\le10$ by the displayed monic quadratic, giving $|d|\le4$ and both coordinate numerators at most 24. For an axial initial seed use $d=1$ and $|t|\le3$. Consequently each known label has common denominator $d^2$ and numerator of size at most $(24+4)^2=784$. The field of the chosen seed has degree at most 12.

For a further three-pin site, clear $d^2$ times its Cramer determinant. The denominator has conjugates bounded by $16\cdot8=128$ and each numerator by $2\cdot(2\cdot784)\cdot2=6272$. For an axial site $dt$ satisfies a monic quadratic with coefficients bounded by 8 and 800, so $|dt|<34$ at every embedding. Uniformly use coordinate numerator bound 8192 and denominator bound 128. Two sites over a common seed belong together to a field of degree at most $12\cdot2\cdot2=48$. For physically distinct sites one cleared coordinate difference is a nonzero algebraic integer of absolute norm at most $(2\cdot8192\cdot128)^{48}=2^{1008}<p$. Thus distinct sites do not merge. The unit-circle test $XY=1$ and the omitted-axis test $X=Y$ are also faithful: their respective cleared numerator bounds are $8192^2+128^2<2^{27}$ and $2\cdot8192$, with degree at most 24. The denominators and the seed's distinct palette labels likewise have nonzero norms below $p$. Reduction at one prime in the full compositum simultaneously sends all candidate roots into $\mathbb F_{p^4}$: every new root is quadratic over the same seed residue field. Both roots are enumerated without requiring independent choices to lift.

The [complete receipt](six-of-seven-calibrated-replay.json) records every seed index in every palette and the exhaustive branch maxima. Run

    node six-of-seven-calibrated.mjs

from this directory. The checker gives a finite algebraic certificate for the calibrated portion. The no-calibrated-site case is separate.
