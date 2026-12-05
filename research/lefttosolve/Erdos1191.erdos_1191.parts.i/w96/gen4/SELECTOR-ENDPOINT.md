# Endpoint for circle separation and conditional gains from finite residues

The [undilated thinning construction](METRIC-WEYL-THINNING.md) obtains every relative density below $1/3$. The following bounds concern a selector that certifies the separation of two new summands from one old and one new summand by disjoint sumsets in a quotient. They do not bound the density of all admissible subsets of an individual Sidon set.

## A measurable circle selector

Write $\mathbb T=\mathbb R/\mathbb Z$ with normalized Lebesgue measure $\mu$. Let $F$ be a nonempty finite subset of the integers, $\alpha$ an irrational real, and $E\subseteq\mathbb T$ measurable. Suppose
$$
(E+E)\cap\bigcup_{f\in F}(E+\alpha f)=\varnothing.
$$
Then $\mu(E)\le1/3$. If $F$ contains two distinct marks, the inequality is strict.

Here are details for arbitrary measurable $E$. For a nonempty compact $K\subseteq\mathbb T$ and a prime $p$, let $C_p$ consist of the indices of grid arcs $[j/p,(j+1)/p)$ meeting $K$. Hence $|C_p|/p\ge\mu(K)$. If $j\in C_p+C_p$ modulo $p$, every point in the grid arc indexed by $j$ is at circle distance at most $3/p$ from $K+K$. Cauchy–Davenport bounds the number of such indices below by $\min(p,2|C_p|-1)$. The compact set $K+K$ has closed shrinking neighborhoods whose measures converge to $\mu(K+K)$. Sending $p$ to infinity gives $\mu(K+K)\ge\min(1,2\mu(K))$. [Cauchy–Davenport theorem](https://www.math.cmu.edu/~af1p/Teaching/AdditiveCombinatorics/PolynomialMethodClassNotes.pdf)

Let $U=\bigcup_{f\in F}(E+\alpha f)$. It is measurable, and every compact $K\subseteq E$ has $K+K$ disjoint from $U$. By inner regularity,
$$
\mu(E)\le\mu(U)\le1-\min(1,2\mu(E)).
$$
Thus $\mu(E)\le1/3$. At equality, $U$ and every $E+\alpha f$ agree up to a null set. For distinct $f,f'$ this makes $E$ invariant up to null sets under translation by the irrational $\alpha(f-f')$. Each nonconstant Fourier coefficient of its indicator is then zero, since it is unchanged by multiplication by $\exp(2\pi i k\alpha(f-f'))\ne1$ for $k\ne0$. Completeness of the trigonometric system makes the indicator constant almost everywhere, impossible at measure $1/3$. This proof does not require the sumset of an arbitrary Lebesgue-measurable set to be measurable.

For a singleton $F=\{f\}$, $E=\alpha f+(1/3,2/3)$ has measure exactly $1/3$ and satisfies the required separation. Metric equidistribution along the marks then gives relative density exactly $1/3$. For two or more distinct marks, passing from one arc to finitely many arcs or to any measurable selector leaves the strict measure obstruction in force. Equidistribution gives visiting frequency equal to measure for selectors with boundary of measure zero. The measure bound, by itself, makes no visiting-frequency assertion for arbitrary measurable sets adapted to the sequence.

## Periodic selectors

Fix a modulus $q$, let $P=F\bmod q$, and let $R\subseteq\mathbb Z/q\mathbb Z$ satisfy $(R+R)\cap(P+R)=\varnothing$. Select the marks of $A$ in residue classes $R$. Remove the selected marks through $2\max(F\cup\{0\})$ and at most one upper endpoint for each positive difference of $F$. The same four sum checks as in the thinning proof show that the survivors can follow $F$. If their number before the finite removals is $N_R(x)$, their count through $x$ is $N_R(x)+O_{A,F,q}(1)$. Their lower and upper relative frequencies are therefore precisely those of $N_R(x)/A(x)$. If each residue has relative frequency $w_j$, their relative density is $\sum_{j\in R}w_j$. Multiplication by a unit modulo $q$ only relabels these conditions and weights.

Suppose all old marks have the same residue $r$ modulo a prime $p$, and $A$ is equidistributed modulo $p$. Taking $R=r+S$ reduces the condition to $(S+S)\cap S=\varnothing$. The maximum relative density certified by this test is $\lfloor(p+1)/3\rfloor/p$. Cauchy–Davenport gives the upper bound. For $p=3k+2$ take $S=\{k+1,\ldots,2k+1\}$, and for $p=3k+1$ take $S=\{k+1,\ldots,2k\}$. Both intervals avoid their doubles modulo $p$. For $p=3$ take $\{1\}$. In particular a balanced parity distribution and a single old parity give density $1/2$ by taking the opposite parity. Without balance the same choice retains precisely the frequency of that parity when the frequency exists.

A single Sidon set can defeat **all** the periodic separation tests at once. Fix $f_0\in F$ and put $A=\{f_0+(n+3)!:n\ge0\}$. The factorials form a Sidon set: each mark after the first exceeds twice its predecessor, so equality of two pair sums forces their largest summands to agree, then the other summands agree. Translation preserves this property. For every fixed $q$ all sufficiently late members of $A$ are $f_0$ modulo $q$. Any $R$ satisfying the separation condition excludes $f_0\bmod q$, since otherwise the residue $2f_0$ belongs to both sumsets. Only finitely many marks survive even if the modulus and a unit multiplier are chosen after observing $A$. This example has zero critical lower limit. Its role is to rule out a universal positive **relative-frequency** guarantee from a fixed periodic separation test on arbitrary inputs.

For a modulus fixed in advance, there is a further conditional obstruction. If any positive-critical-liminf Sidon set $S$ exists, then $f_0+qS$ is also Sidon, is entirely in the old residue $f_0$, and has critical lower limit $L(S)/\sqrt q>0$. Indeed its count at $x$ differs by at most one from $S(\lfloor(x-f_0)/q\rfloor)$, and the normalizing factors at these two arguments have limiting ratio $1/\sqrt q$. Thus positivity alone cannot rescue a particular prescribed modulus. This conditional construction depends on $q$.
