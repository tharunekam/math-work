# Excluding fourteen diameter endpoints at eighteen sites

An eighteen-point planar set in general position with only eight positive distances would have at most thirteen nonisolated diameter vertices. The [endpoint-chain theorem](eight_step_chain.md) gives at most fourteen and forces seven opposite diameter pairs at fourteen. The [sparse-edge exclusion](fourteen_sparse_edges.md) shows that in the remaining case exactly one of the two six-step connectors of every consecutive pair of matched diameters is an additional diameter. The other connector always has the second-largest length $H$. We exclude this final case here.

Normalize the diameter to one. As in the preceding proof, write $x,y$ for the two opposite hull-side lengths at a transition, and $\alpha_x=2\arcsin(x/2)$, $\alpha_y=2\arcsin(y/2)$. Then $1-H^2=2xy\cos((\alpha_x+\alpha_y)/2)$ is the same strictly increasing function of the positive side coordinates at every transition. The oriented diameter vector turns by $\alpha_x+\alpha_y$. In units of the current ordered diameter vector, the first-strand hull increment is $1-e^{i\alpha_x}$ or $e^{i\alpha_y}(1-e^{i\alpha_x})$.

## At most two observed side lengths

Monotonicity forces a constant unordered side pair at each of the seven transitions. Write its two angles as $\alpha,\beta$, allowing equality. Their sum is $\theta=\pi/7$ by the half-turn of the diameter vectors. Put $q=e^{i\theta}$, $z=e^{i\alpha}$. In units of the current diameter direction the four choices of first-strand increment, numbered $0,1,2,3$, are
\[
              1-z,\quad z-q,\quad 1-q/z,\quad q/z-q.
\]
These expressions run over both side orders and both possible extra connectors. After a similarity the ordered diameter directions are $q^j$ for $0\le j\le6$, and the first endpoint starts at zero. The seven increments multiplied by their respective directions must sum to one, since the strand ends at the opposite endpoint of its starting diameter.

The [exact verifier](fourteen_equal_turn.py) visits every word of length seven over four letters, identifying only cyclic reindexing and exchange of the names $\alpha,\beta$. If $d$ is the chosen relative first-strand increment, the same transition read from opposite diameter endpoints has relative increment $1-q-d$. Thus the extension of a word to the opposite seven indices toggles the low bit of each symbol. Shifts of this fourteen-word implement the cyclic symmetry. Exchanging $\alpha,\beta$ toggles the high bit in the original seven symbols.

Closure takes the form $Az+Bz^{-1}+C=0$, with $A,B,C$ integral in $\mathbb Q(q)$. On the unit circle this and its conjugate yield
\[
                 (|A|^2-|B|^2)z=B\bar C-\bar A C .
\]
The calculation uses the exact integer basis $1,q,\ldots,q^5$ with $q^7=-1$ and $\Phi_{14}(q)=0$. In 567 of the 586 classes the displayed equation uniquely determines a nonunit value. In nine classes the nonzero closure quadratic $Az^2+Cz+B$ has roots $1,q$, both giving a zero side. Nine further classes force $z^2=q$, where $0<\alpha<\pi/7$ uniquely chooses $z=e^{i\pi/14}$. Direct cyclotomic computation in $\mathbb Q(e^{i\pi/14})$ gives at least nine squared lengths in each class.

The sole formally closed family is the word $0,1,0,1,0,1,0$. Its site coordinates are linear in $z$, with coefficients in $\mathbb Z[q]$. Squared lengths multiplied by $z$ are polynomials of degree at most two upon substituting $\bar z=z^{-1}$, and twelve different such polynomials occur. A specialization with at most eight lengths requires one of the differences among the first nine polynomials to vanish. In each of these differences $F$ the code strips all factors for $z=0,1,q$, none admissible. It uses the prime 100003 and an element of order fourteen there (checked by $q^7=-1$, $q\ne-1$) to reduce the coefficients. The degree of every residual nonconstant $F$ is preserved. For each, the code finds nine of the twelve polynomials whose 36 pair differences all have gcd one with $F$ after reduction. Their resultants with $F$ are therefore nonzero after reduction, and hence nonzero over $\mathbb Q(q)$: a degree drop in a difference only supplies a power of the preserved nonzero leading coefficient of $F$ in the Sylvester determinant. No root of $F$ can collapse any pair in that selected nine. There were 33 residual nonconstant checks. [Exact output](fourteen_equal_turn.txt)

## Three observed side lengths

Every side has rank at most three, since it can be extended strictly to a six-step chord in five steps. A rank-three side requires all six of its containing six-step intervals to be diameters. Exactly one interval in each opposite pair of six-step intervals is a diameter. Thus six consecutive diameter intervals require seven consecutive ones: after six successive starting indices, their six opposite indices are excluded, leaving the one remaining opposite pair immediately adjacent to the original run on its two ends. Choose indexing so the seven diameter six-step intervals start at $1,\ldots,7$. Then only sides starting at 6 or 7 can be rank three. For every transition $i=0,\ldots,6$ the extra unit connector is the segment $p_{i+1}p_{i+7}$.

Write $a<b<c$ for the three observed side lengths and $\alpha,\beta,\gamma$ for their respective apex angles. Since there are at most two occurrences of $c$, the transitions without $c$ have a single unordered side pair by strict monotonicity. It must be $b,b$, and the one or two exceptional transitions must have pair $a,c$. Indeed $b,c$ or $c,c$ would strictly dominate any pair chosen from $a,b$. The only pair from $a,b$ not coordinatewise dominated by $a,c$ is $b,b$. The exceptional transitions can only occur at indices 0 or 6, because the possible $c$ sides have full hull indices 6 or 7; in particular transitions 1 through 5 are normal.

Two consecutive normal transitions among indices 1 through 4 give a two-step first-strand chord of length $2b\cos\beta$, because the relative increments there are identically $1-e^{i\beta}$ with diameter turns $2\beta$. For instance, at two-step starting index 1 the enclosing six-step intervals start at $-3,-2,-1,0,1$, including a non-diameter interval of rank seven. Four extensions inside that interval give rank at most three to this two-step chord. It exceeds $b$: at least five normal transitions with turn $2\beta$ occur, so $\beta<\pi/10$. Thus it has rank three and $c=2b\cos\beta$.

Equality of the two connector formulas gives $b^2\cos\beta=ac\cos((\alpha+\gamma)/2)$. Substitute the expression for $c$ to get $b=2a\cos((\alpha+\gamma)/2)$. The corresponding sine addition formulas are
\[
 \sin(\beta/2)=\sin(\alpha+\gamma/2)-\sin(\gamma/2),\qquad
 \sin(\gamma/2)=2\sin(\beta/2)\cos\beta
               =\sin(3\beta/2)-\sin(\beta/2).
\]
It follows that $\alpha+\gamma/2=3\beta/2$ since both arguments are in $(0,\pi/2)$: $\alpha<\beta<\pi/10$ and $\gamma<\pi/3$. If $E$ is the number of exceptional transitions, $E\in\{1,2\}$ and the summed-turn equation is
\[
              (7-E)2\beta+E(3\beta+\gamma)/2=\pi .
\]

The [second interval verifier](fourteen_three_sides.py) uses the same integer outward arithmetic as the sparse-edge calculation. It sets $t=\tan(\beta/2)$, whose physical range is inside $0<t<1/6$ because $\beta<\pi/10$. In this range $\cos\beta\ge35/37$ and $b\cos\beta=2\sin(\beta/2)\cos\beta$ increases strictly, so $\gamma$ and the summed turn are strictly increasing. Also $\beta<1/3$ and $\sin(\gamma/2)<1/3$, which bounds each turn by $\pi/3$ and makes the sign of the half-sum cosine separate the true root. Positive sign at $t=1/10000$ excludes smaller $t$ by monotonicity. After bracketing the root, the code enumerates even all $\binom7E$ possible exceptional locations and both side orders. Each relative increment is $1-e^{i\alpha_x}$ since the connector $p_{i+1}p_{i+7}$ is the diameter throughout. None of the 14 one-exception words or 84 two-exception words can have displacement one. [Exact output](fourteen_three_sides.txt)

This completes the fourteen-endpoint restriction. Configurations with thirteen or fewer diameter endpoints remain possible under the present arguments; no unrestricted eighteen-site theorem follows.
