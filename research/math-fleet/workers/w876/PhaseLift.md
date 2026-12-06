# Three cyclic lifts with a common sum-separating phase

For every fixed \(0<\gamma<1/\sqrt3\) there is a recursively constructible infinite Sidon set \(A\subset\mathbb N\) for which
\[
 A(x)\gg_\gamma x^{1/3}\quad\text{at every sufficiently large cutoff},\qquad
 \limsup_{x\to\infty}A(x)/\sqrt{x}\ge\gamma.
\]
Here \(A(x)=|A\cap[1,x]|\). The construction places three representatives of each unused modular label on a larger circle. Their phases differ by one third of a turn. A single arc retains almost one representative per label and separates the resulting sums from the old marks. This improves the peak coefficient approached in W876's Gluing.md while keeping the cube-root floor. Krückeberg's classical subsequence coefficient is \(1/\sqrt2\). Ruzsa and Cilleruelo obtain a stronger uniform exponent by other methods. We make no priority claim for simultaneous bounds. [Cilleruelo and Nathanson, pp. 1–2](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf) [Cilleruelo's uniform construction](https://doi.org/10.1016/j.aim.2014.01.011)

## Finite extension

Maintain a finite Sidon set \(P\) with size \(p\) and maximum \(X\le Cp^2\), where \(C=4/\gamma^2\). Start with a sufficiently large finite cyclic ruler, taking its ordinary representatives shifted into the positive integers. Fix a rational \(\alpha<1/3\) with \(3\alpha>\sqrt3\gamma\), and set \(\delta=(1-3\alpha)/2\). Choose a fixed positive integer \(K\) so large that \(3\alpha(1-1/(2K))>\sqrt3\gamma\) and \(2C/K<\delta/2\). At each stage choose a prime \(Kp^2\le q\le2Kp^2\) by Bertrand's postulate, and put \(v=q(q-1)\), \(D=3v\), \(s=3q-2\).

Use Ruzsa's CRT ruler \(R\) in \(\mathbb Z/v\mathbb Z\). Its labels satisfy \(r_i\equiv i\pmod{q-1}\) and \(r_i\equiv g^i\pmod q\) for \(0\le i<q-1\) and a primitive root \(g\). A nonzero directed difference determines \(h=i-j\ne0\) modulo \(q-1\). Reducing modulo \(q\) gives \(g^j(g^h-1)\), so the difference determines both indices. Each directed nonzero residue has at most one representation. [Martin and O'Bryant, *Constructions of generalized Sidon sets*, §2](https://www.math.ubc.ca/~gerg/papers/downloads/CGSS.pdf)

For each positive old difference, remove an endpoint of its ordered representation in \(R\), if it has one. These differences are smaller than \(v\) since \(X\le Cp^2\). The surviving ruler \(R_0\) has at least \(q-1-\binom p2\) marks. In the larger circle \(\mathbb Z/D\mathbb Z\), take all three lifts of each surviving label. The additive phase
\[
 \phi(z)=s z/D\pmod 1
\]
satisfies \(\phi(v)=1/3\), because \(s\equiv1\pmod3\). Any half-open arc of length \(\alpha<1/3\) contains at most one of the three phases of a label. Averaging over translates of the arc gives a set \(S\) with at least \(3\alpha |R_0|\) marks. For an integer calculation use \(\lfloor\alpha D\rfloor\) grid sites and average over all \(D\) starts. This changes the lower bound by \(O(q/D)\), absorbed by the strict margins.

Rotate \(S\) on the larger circle so every prefix of \(l\) sites has at least \(l|S|/D\) marks for \(0\le l\le D\). Starting at a minimum of the cumulative sum of \(1_S-|S|/D\) does this. The phase interval rotates rigidly, and projection of the retained labels modulo \(v\) remains injective since \(v\mid D\).

Take \(M>3X\), translating the phase arc to a center within \(h=s/D=O(1/q)\) of \(1/2\). Successive integers starting at \(3X+1\) move the center forward in steps of \(h\) modulo one. At most \(\lceil1/h\rceil\) steps suffice to reach the interval of width \(h\) immediately following the desired center. Thus \(M\le3X+O(q)=O_\gamma(p^2)\). Define \(B\) as \(M\) plus the rotated ordinary representatives. All new phases lie between \(1/2-\alpha/2-O(h)\) and \(1/2+\alpha/2+O(h)\). Consequently \(2\phi(B)-\phi(B)\) has ordinary representatives between \(\delta-O(h)\) and \(1-\delta+O(h)\). All old phases lie in \([0,hX]\subset[0,\delta/2)\) for sufficiently large \(q\).

Every positive difference in \(B\) identifies its endpoints. It projects modulo \(v\) to a directed difference of distinct labels, which determines the labels, and each retained mark uses a distinct label. Old positive differences are absent by the endpoint deletions. A mixed positive difference exceeds the old diameter because \(M>3X\). A new internal difference equal to a mixed one would give an old mark in \(B+B-B\), contrary to phase separation. Equality between two mixed differences gives a shared internal difference or identical ordered pairs. Thus \(P\cup B\) is Sidon.

## All cutoffs and the intermediate valley

At the landmark \(Y=M+D=(3+o(1))q^2\) one has
\[
 |B|/\sqrt Y\ \ge\ \sqrt3\,\alpha(1-1/(2K))-o(1)>\gamma
\]
for every sufficiently large stage. The new maximum is below \(Y\le C|P\cup B|^2\), closing the induction. The landmarks increase when the initial size is sufficiently large since the number of new marks is bounded above and below by fixed positive multiples of \(p^2\).

For \(x\) from the previous landmark to \(p^3\), the old marks give \(A(x)\ge p\ge x^{1/3}\). For \(p^3\le x\le Y\), the rotated prefix gives \(A(x)\gg_\gamma x/q\gg_\gamma x/p^2\ge c_\gamma x^{1/3}\), using \(M=o(p^3)\) and \(|B|/D\gg_\gamma 1/q\). These two estimates cover every sufficiently large cutoff. All stage choices can be made by finite search.

At \(x=p^3\) the set still has only \(O_\gamma(p\log p)\) marks. The full CRT ruler has \((q-1)(q-2)\) distinct directed differences, all nonzero both modulo \(q\) and modulo \(q-1\). Hence they exhaust all such residues. For a nonprincipal character modulo \(v\), expanding the squared modulus of its sum on the ruler gives \(q\) minus the two character sums on the subgroups of multiples of \(q\) and of \(q-1\). Each subgroup sum is either zero or the subgroup order. All nonprincipal Fourier coefficients therefore have modulus at most \(\sqrt q\). Fourier inversion on a cyclic interval of \(l\) sites gives at most \((q-1)l/v+O(\sqrt q\log v)\) ruler marks, by the geometric-sum bound \(v/(2\min(k,v-k))\) at nonzero frequency \(k\). At \(x=p^3<v\), the interval in the large circle projects to one cyclic interval of at most \(p^3+1\) sites in the smaller circle. The injective labels therefore give at most \(O_\gamma(p\log p)\) new marks. Future blocks start above this cutoff because the current block has \(\gg_\gamma q\) marks with distinct positive differences and thus diameter \(\gg_\gamma q^2\gg p^3\). The Erdős 1191(ii) bound fails at these intermediate cutoffs for every fixed logarithmic exponent.

## Finite replay

PhaseLiftExample.py checks the stage from \(\{1,2,4\}\) with \(q=251\), including every rotation prefix, the three-lift exclusion, the centered phase inequalities and every unordered pair sum in the resulting union. It uses the Python standard library.
