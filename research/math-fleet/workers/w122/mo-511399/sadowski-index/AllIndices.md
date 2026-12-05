# All positive Pell indices for inputs through 100,000

For every positive integer pair $(t,s)$ with $s^2=33t^2+46t+17$, every positive input $x\le100{,}000$ for which
$$
(1+x)\,(1+(12t+7)x)\,(1+(12t^2+19t+8)x)
$$
is a square is listed below. The eleven pairs all belong to Christopher Sadowski's five known sections. In particular a sixth input in this family must exceed 100,000.

| $t$ | All positive square inputs through 100,000 |
| ---: | --- |
| 4 | 4, 8, 17, 89 |
| 47 | 47, 89, 189, 911 |
| 9,932 | 9,932, 18,704, 39,729 |
| Every other positive Pell parameter | None |

The parameter descent and the first modular sieve are in [README.md](README.md). That sieve leaves eleven triples $(\text{seed},x,j_0)$ with $j\equiv j_0\pmod{2520}$. The two arguments below determine the index exactly. The original six-input problem permits other families and unrestricted positive inputs.

## Lifting the eleven index classes

Write $j=j_0+2520n$. For a proposed additional modulus $q$ and a listed prime $p$, compute the Pell recurrence at these indices modulo $p$. Check that its state repeats after $q$ steps in $n$. If the cubic product is a quadratic nonresidue at $n\bmod q$, that residue is impossible for every integer $n$ in the class. For every row and every $q$ used, the intersection of admissible residues over its listed primes is exactly $\{0\}$. It follows that $q\mid n$, and all such $q$ contribute their least common multiple. The resulting necessary modulus $M$ for $j-j_0$ is strictly larger than $10^{190}$ in every row.

The [compact certificate](singleton-certificates.json) contains each prime, period, original section, and combined modulus. [Its independent checker](check_lift.py) verifies primality by trial division, computes the $2520$-step trace through the scalar recurrence $L_{i+2}=2114L_{i+1}-L_i$, checks period closure on two successive shifted-coefficient coordinates, and retests every surviving class. It also substitutes the five original sections at each $j_0$ into the cubic and checks that $x$ equals the indicated section. The discovery program used multiplication of pairs in the quadratic algebra modulo $p$.

## A uniform upper bound for the index

Fix one of the ten possible values of $x$. Let $y$ be an integer ordinate. Set
$$
S=12x(x+1),\quad L=12xt+7x+1,\quad Z=SL,\quad W=12xSy,
$$
and $b=S(5x-2)$, $c=S^2(3x+1)(4x+1)$. The identity
$$
12x(1+(12t^2+19t+8)x)=L^2+(5x-2)L+(3x+1)(4x+1)
$$
gives $W^2=Z^3+bZ^2+cZ$. Consequently $X=9Z+3b$ and $Y=27W$ give an integral solution of
$$
Y^2=X^3+AX+B,\qquad A=27(3c-b^2),\quad B=27(2b^3-9bc).
$$
For all ten choices of $x$, direct integer arithmetic gives $|A|<10^{33}$ and $0<|\Delta|<10^{100}$ for the polynomial discriminant $\Delta=-4A^3-27B^2$. The complete coefficients and discriminants are in [height-models.json](height-models.json).

Hajdu and Herendi's Theorem 1 bounds $\log\max(|X|,|Y|)$ by
$$
5\cdot10^{64}c_1\log(c_1)(c_1+\log(c_2)),\quad
c_1=\tfrac {32}{3}|\Delta|^{1/2}(8+\tfrac12\log|\Delta|)^4,\quad
c_2=10^4\max(16A^2,256|\Delta|^{2/3}).
$$
The theorem applies because the coefficients and point are integral and the polynomial discriminant is nonzero. [L. Hajdu and T. Herendi, *Explicit Bounds for the Solutions of Elliptic Equations with Rational Coefficients*, Journal of Symbolic Computation 25 (1998), 361–366, Theorem 1](https://doi.org/10.1006/jsco.1997.0181). [Authors' PDF, p. 2](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf).

Using $\log10<3$ gives $c_1<(32/3)10^{50}160^4<10^{61}$ and $c_2<10^{74}$. In particular $\log(c_1)<183$ and $\log(c_2)<222$. The upper bound is smaller than $5\cdot10^{64}\cdot10^{61}\cdot183(10^{61}+222)<10^{190}$. These relaxed estimates use integer comparisons only.

The positive recurrence gives $t_{j+1}>1057t_j>e\,t_j$, and $X>t_j$ for every positive input and parameter. Hence $j<\log X<10^{190}$. Because $j,j_0\ge0$, $j_0\in\{0,1\}$, $j\equiv j_0\pmod M$, and $M>10^{190}$, one has $j=j_0$. These are precisely the indices and original marks in the table.

## Reproduction

Run the initial sieve and its independent C++ replay as described in [README.md](README.md). Then use these commands in the same directory. Python requires SymPy for discovery; the compact certificate checker uses only the Python standard library.

```sh
python lift.py --max-period 800 --prime-bound 300000 --output lift-strong.json
python close.py
python check_lift.py
```

The checker output is preserved in [check-lift.log](check-lift.log). The all-index result combines the finite certificate with the published elliptic-height theorem and the preceding elementary deductions. The Lean algebra source verifies coordinate identities separately.
