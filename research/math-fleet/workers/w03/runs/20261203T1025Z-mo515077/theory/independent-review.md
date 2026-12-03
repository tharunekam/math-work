# Independent review of the central quotient and initial spheres

I checked the ordinary mathematical arguments in [STRUCTURE.md](STRUCTURE.md) against the [registered target](../registered-statement.lean). The reviewed source has SHA-256 `bb2d1db1f66cae4234c95547d3fc411c9755e11ef6b9b976cf2617ece11556fe`. The quotient formula, integral-group growth series and two finite initial-sphere bounds follow from the arguments given. Unimodality after the first congruence identifications remains open in this analysis. This is a mathematical review with no Lean checker verdict.

## The two lifts

For $n>2$, reduce the integral matrices $S,T$ modulo $n$. Write $z=-I=S^2$ and $Q=G/\{I,z\}$. The translations $T^k$ have diagonal entries $1$ and upper-right entry $k$, so they are distinct for $k\bmod n$ and none equals a negative translation. The quotient here divides by precisely these two scalar matrices. This matters at composite moduli, whose rings can have other square roots of $1$.

Every shortest word downstairs lifts letter by letter. When it contains $s$, replacing that letter's lift $S$ by $S^{-1}=zS$ switches the sign of the result at the same cost. Projection gives the reverse length inequality. This determines both lifts outside the translation subgroup and also handles translations with an $s$-containing geodesic. A purely translational geodesic for $t^k$ lifts to $T^k$ by injectivity on the translation subgroup. Consequently $d_G(T^k)=d_Q(t^k)$.

For the other lift, prefix an arbitrary lift of a shortest word for $st^k$ by the choice of $S$ or $S^{-1}$ giving $-T^k$. Conversely, a word for $-T^k$ has a first letter of the form $S^{\pm1}$ after a translation prefix $P$. Moving $P$ to the end conjugates the product by $P$ and preserves it, since $P$ commutes with $-T^k$. After projecting, deletion of the initial $s$ gives a spelling for $st^k$ of length one less. These two inequalities give $d_G(-T^k)=1+d_Q(st^k)$, including $k=0$.

Start with two copies of every quotient sphere and move each negative translation from $d_Q(t^k)$ to $1+d_Q(st^k)$. This yields the stated counting identity. A delayed class at distance $d$ has only pure translations among its geodesics, hence equals $t^d$ or $t^{-d}$. Its delay is at most two by appending $S^2$. At even $n>2$, reduction mod $2$ and the permutation sign of the action on the three nonzero vectors give the same parity to both lifts and odd sign to each letter. Each positive delay is then exactly two. These facts justify both bounds stated in the note. The $n=2$ graph has six vertices and two distinct involutory neighbors per vertex. Its layer counts are $1,2,2,1$.

## Integral growth and the finite cutoff

The integral projected calculation uses the classical presentation $\mathrm{PSL}_2(\mathbb Z)=\langle s,r\mid s^2=r^3=1\rangle$ with $r=st$. For a left coset $g\langle r\rangle$, the alternating hexagon has the six vertices $gr^i,gr^is$ for $0\le i<3$. Each $t$-edge belongs to exactly one such hexagon, since the directed edge $u\longrightarrow usr$ is the edge $g s\longrightarrow g r$ with $g=us$. Each $s$-edge is shared by the two hexagons associated with the endpoints' $r$-cosets. Suppressing the degree-two vertices of the free-product tree yields the adjacency tree of these hexagons.

In a hexagon entered on an $s$-edge with endpoint distances $m,m+1$, the alternative five-edge arc has four new vertices at distances $m+1,m+2,m+3,m+2$ in that order from the nearer endpoint. The two forward $s$-edges have minima $m+1,m+2$. Excursions in a child can only return through the same entrance edge and cannot improve distances between its adjacent endpoints. The two sides of the root $s$-edge therefore contribute equal series $H$ satisfying
$$H=x+2x^2+x^3+(x+x^2)H.$$
This derives the projected series $1+x+2H=(1+2x+2x^2+x^3)/(1-x-x^2)$ independently of any numerical fit.

A nonzero $t^k=(sr)^k$ has exactly $2|k|$ reduced free-product syllables. Any spelling with at most $|k|$ letters containing $s$ has fewer syllables. Thus a shortest spelling uses translations alone. For the negative lift, the change of sign preserves word parity, and appending $S^2$ realizes the extra two letters. The identity coset has lengths $0,2$. The resulting first integral sphere counts are $1,4,11,20,32,52,84$, and from index three onward they are twice the projected counts.

For either row of a word matrix of length $d$, its absolute entries in descending order are bounded by $(F_{d+1},F_d)$. A letter exchanges the entries up to sign or replaces one by their signed sum while retaining the other. The induction bounds the new larger entry by $F_{d+1}+F_d$ and the smaller by $F_{d+1}$. When $n>2F_{d+1}$, entrywise congruence implies equality on the entire integral radius-$d$ ball. Every finite spelling lifts, so this proves equality of sphere sizes through index $d$ as stated.

The stronger bound for $\alpha=27/20$ also checks. For a shear $T^j$, its largest singular value is the positive root $\lambda(j)$ of $x^2-jx-1=0$ for $j\ge0$. The three rational tests $a^2-ja-1>0$ at $a=\alpha^{j+1}$ hold for $j=1,2,3$. For $j\ge3$, $\lambda(j)/j=(1+\sqrt{1+4/j^2})/2$ decreases, proving the induction in the source. If a translation run cancels to exponent zero, its norm is one. The sum of the remaining absolute exponents is bounded by the number of translation letters, and the number of such runs is at most one plus the number of rotation letters. Thus every entry in the radius-$d$ ball has magnitude at most $\alpha^{d+1}$, which gives the claimed alternative cutoff.

## Scope of the result

The integral series rests on the free-product presentation and its tree. New relations in finite congruence quotients can identify vertices across those branches. The size of a finite sphere after the injectivity cutoff cannot be read from that series alone. The finite central-quotient formula is exact at every depth, but it still requires information on the finite quotient spheres and the positions of delayed translations. The reviewed arguments establish neither a universal peak nor a finite counterexample.
