# Bounded-order character twists of Gold powers

Let $F=\mathbb F_{2^n}$, $S=2^n$, $D=2^s$, $1\le s<n$, and $\gcd(s,n)=2$. On $F^\times$ write $f(x)=\chi(x)x^{D+1}$, where $\chi(x)=x^e$ has order $k=(S-1)/\gcd(e,S-1)>1$. Define $f(0)=0$. The conclusions apply to every such twist, and in particular to the unit exponents in A401119. They persist under Frobenius rotations and under compositional inversion of a permutation. For fixed $s,k$, every sufficiently large admissible degree has a fiber with at least six inputs. The bounds below are uniform in the choice of character of that order.

## Character image larger than the cubic group

For $k\ne3$ it suffices that $\sqrt S\ge12Dk^5$. More precisely the construction has at least
$$
S/k^5-6D(\sqrt S+1)
$$
valid parameter values. At least that many divided by $16k$ distinct derivative outputs have six or more inputs when the bound is positive.

Choose $\eta$ in the image of $\chi$ outside $\mathbb F_4$; the only nontrivial subgroup of $\mathbb F_4^\times$ has order three. Take $a$ with $a^D=\eta$. Then $a\ne\eta$ by the fixed-field hypothesis. For $u\in F$ put
$$
Y=(u^D+u+1+\eta)/(a+\eta),\qquad X=u+aY .
$$
By direct substitution,
$$
X^D+X+1=\eta(Y^D+Y+1).
$$
Look for all four $X+c$, $c\in\mathbb F_4$, with a shared nonzero character value $\lambda$, and both $Y,Y+1$ with value $\eta\lambda$. Every pair at increment one inside the first four then has output $\lambda(X^D+X+1)$, since $c^D=c$. The second pair has the same output by the displayed relation. The different character values separate the two groups.

The six polynomials $X+c,Y,Y+1$ in $u$ have degree $D$. Their derivatives are respectively $\eta/(a+\eta)$ and $1/(a+\eta)$, so each has only simple roots. The four within the first group have disjoint roots as do the two in the second. A shared root between groups would give $X\in\mathbb F_4$, $Y\in\mathbb F_2$ and hence $1=\eta$ in the displayed relation. Thus all six geometric zero sets are disjoint.

On their common nonzero locus impose the five character ratios with denominator $X$, using the three other first-group forms and both second-group forms. Expand the five tests by multiplicative-character orthogonality, identifying the image of $\chi$ with complex $k$th roots of unity. Each nonzero frequency vector has a numerator with an exponent nonzero modulo $k$ at one of its private simple zeros. Reducing powers modulo $k$ makes the product a polynomial up to a nonzero scalar, without changing its character on the locus. Its number of distinct geometric roots is at most $6D$ and it is not a $k$th power up to scalar. The usual Weil bound gives at most $(6D-1)\sqrt S$ in absolute value for its complete character sum. Removing excluded zeros costs at most $6D$. The trivial frequency contributes at least $S-6D$ points before division by $k^5$. Averaging proves the lower bound above. For fixed output and $\lambda$, both $X$ and $Y$ satisfy a specified equation of the form $v^D+v=b$, with at most four solutions each. Then $u=X+aY$ is determined. This gives the output count. [Weil character sum bound, Theorem 2.4](https://doi.org/10.1016/j.ffa.2005.08.003)

## The cubic character

For $k=3$ define $T=3^5=243$ and
$$
G=2+T\left(D(D-1)-2+\tfrac23(2D+5)\right).
$$
A six-input fiber exists whenever $S+1-G\sqrt S-(T/3)(2D+5)>0$. In particular, for $s=2$ this covers all admissible $n\ge26$.

Fix $\omega\in\mathbb F_4$ of order three. Take the smooth projective Hermitian curve $C$ with affine equation $X^D+X=Z^{D+1}$. Impose the following five character ratios:
$$
\chi((X+c)/X)=1\quad(c\in\mathbb F_4^\times),\quad
\chi((Z+\omega^2)/X)=\omega,\quad
\chi((Z+\omega)/X)=\omega^2 .
$$
The four inputs $X+c$ then give the usual Gold derivative times $\lambda=\chi(X)$. The pair $Z+\omega^2,Z+\omega$ gives this same output, since in characteristic two
$$
\omega(Z+\omega^2)^{D+1}+\omega^2(Z+\omega)^{D+1}=Z^{D+1}+1=X^D+X+1.
$$
Each of these two character values differs from $\lambda$. All six inputs are distinct.

Realize each ratio condition by adjoining a cube root of the ratio divided by a field constant whose character is the prescribed value. The resulting cover is geometrically connected of degree $T$. Indeed $X+c$ vanishes at the unique point $(c,0)$ with order $D+1\equiv2\pmod3$. Each $Z+\omega^i$ vanishes at $D$ distinct simple points, since the $X$ equation is separable, and none occur among the four points $(c,0)$. The five numerators therefore have private zeros with multiplicity coprime to three. No nontrivial product of the five ratios with exponents modulo three is a cube. This proves full geometric Kummer rank also for the chosen constants.

The genus of $C$ is $D(D-1)/2$. Its unique point at infinity has $v(Z)=-D$, $v(X)=-(D+1)$. All branch points of the cover occur among the four $(c,0)$, the $2D$ points above $Z=\omega,\omega^2$ and infinity. Each has ramification index three: the nonzero valuation of one coordinate is coprime to three, and tame geometric inertia is cyclic in a group of exponent three. Riemann–Hurwitz gives twice the cover genus equal to $G$. Hasse–Weil counts at least $S+1-G\sqrt S$ rational points. At most $(T/3)(2D+5)$ lie over the discarded branch locus. At any remaining rational point all five ratios realize the stated values. [Hermitian curve genus and point at infinity](https://bibliotekanauki.pl/articles/1390467.pdf)

## Verification and scope

Four algebraic identities used in the two constructions compile in Lean 4.33.1. The binary-field replay directly checks every input in each reported collision. The reported zero searches at small field sizes are retained. The character-sum and curve arguments above are written mathematical proofs. They do not yield the full H4 classification. [Lean identities](GoldCharacter.lean) · [Axiom audit](lean.log) · [Checker](check.py) · [Finite-field replay](replay.jsonl)
