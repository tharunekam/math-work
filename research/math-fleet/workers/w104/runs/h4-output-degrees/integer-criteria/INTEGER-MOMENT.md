# One ordinary-integer congruence for the fibre bound

Let $n\ge1$, $d\ge1$, $q=2^n$, $N=q-1$, $M=q^3$, and $E=NM$. In the ring
$$A=(\mathbb Z/M\mathbb Z)[X,Y]/(X^q-X,\;Y^q-Y)$$
form $H=1-(D(X)-D(Y))^E$, where $D(X)$ is any integer lift of $(X+1)^d+X^d$ in characteristic two. In a single variable use the linear functional $T$ on the reduced coefficient vector of length $q$. Its weight is $q$ at exponent zero, $N$ at exponent $N$, and zero at every other exponent. Put
$$V(X)=T_Y(H),\qquad R=T_X\big((V-2)(V-4)\big)\pmod M.$$
Take the representative $0\le R<M$. If $m_b=\#\{x\in\mathbb F_q:D(x)=b\}$, then
$$R=\sum_b m_b(m_b-2)(m_b-4).$$
Consequently the monomial has differential uniformity at most four exactly when $R=0$. This holds for every positive exponent, including nonpermutations. Nonzero derivative directions normalize by scaling the input and multiplying the output by a nonzero scalar.

## Proof

Lift any monic binary irreducible polynomial of degree $n$ to a monic polynomial over $\mathbb Z/M\mathbb Z$, and let $B$ be its quotient ring. This ring is free of rank $n$ over $\mathbb Z/M\mathbb Z$, with residue field $\mathbb F_q$ modulo 2. An element with nonzero residue is a unit, since an inverse modulo 2 lifts by the finite geometric series for a nilpotent error. The multiplicative generator of the residue field lifts to a root $g$ of $T^N-1$. Indeed, if $z$ has solved the equation modulo $2^i$, the adjustment $z+2^iv$ solves it modulo $2^{i+1}$ for a unique $v$ modulo 2 because $Nz^{N-1}$ has nonzero residue. The order of $g$ is $N$, and $\Gamma=\{0,1,g,\dots,g^{N-1}\}$, with the powers of $g$ listed once, maps bijectively onto the residue field.

Every element of $\Gamma$ satisfies $x^q=x$. Summing the $k$th powers over $\Gamma$ gives $q$ for $k=0$ and $N$ for positive multiples of $N$. Other sums vanish by the geometric-series identity since $g^k-1$ is a unit. Thus $T$ computes sums over $\Gamma$ after reduction by $X^q=X$.

For any $z\in B$ whose residue is nonzero, the residue of $z^N$ is one. Starting from $1+2u$, repeated squaring gains at least one factor of two in the difference from one per step. Hence $z^E=1$ in $B$. For $z$ divisible by 2, $z^E=0$ because $E\ge3n$. It follows that $H(x,y)$ is exactly the zero-or-one indicator of equality between the residues of $D(x)$ and $D(y)$. For fixed $x\in\Gamma$, $V(x)$ therefore gives $m_{D(\bar x)}$ modulo $M$. Summing $(V(x)-2)(V(x)-4)$ over $\Gamma$ gives the stated integer moment modulo $M$.

Inputs pair as $x,x+1$, so every fibre has even size. The integer moment is nonnegative and vanishes exactly for fibre sizes 0, 2 or 4. For $q\ge4$ it is at most $q(q-2)(q-4)<q^3$, by summing over inputs. For $q=2$ it is zero. The computed residue is consequently the exact integer.

For even $n$ and an eligible unit exponent, the restriction to the four-element subfield is the identity or squaring. All four subfield inputs give output one, so the catalogue’s uniformity-four test is equivalent to $R=0$. More generally, using $M=2^L$ and $E=N2^L$ computes the indicated moment modulo $2^L$ for any $L\ge1$. Any nonzero residue already excludes the exponent.

## Evaluation

The final congruence uses only ordinary integer coefficient arithmetic. A binary coefficient lift of $D$ can be read from the submasks of $d$. Positive monomial exponents reduce by $u\mapsto1+((u-1)\bmod N)$. The exponent $E=(2^n-1)2^{3n}$ has at most $4n$ bits. The accompanying pure Python verifier performs repeated squaring and obtains bivariate convolutions by ordinary packed-integer multiplication; it independently enumerates binary field fibres in degrees 2 through 7.

The ring $B$ and its polynomial occur only in the proof. The arithmetic cost of the displayed method still grows with $q$; the congruence supplies an alternative number-theoretic target for the unresolved global classification.

The companion Lean theorem `A401119.PowerFilter.distinguishes` verifies the repeated-squaring step for arbitrary commutative rings. The finite-ring construction and coefficient-sum identity are proved above.
