# Ratios in ordered Egyptian triples

Let $p>5$ be prime, let $x\le y\le z$ be positive, and suppose $5/p=1/x+1/y+1/z$. The first denominator satisfies $p<5x\le3p$. The largest denominator is divisible by $p$. Indeed, if it were coprime to $p$, clearing denominators would force $y=pm$, and cancelling $p$ in the identity would give $z\mid pmx$. Coprimality gives $z\mid mx$, although $mx<mp=y\le z$.

Write $z=pt$. When $p\nmid y$, cancelling $p$ now gives $y\mid ptx$, hence $y\mid tx$. Write $k=tx/y$ and $F=5x-p$. Dividing the cancelled identity by $y$ gives $5xt=pt+pk+x$. Thus $x(5t-1)=p(t+k)$. Since $x<p$, there is a positive $u$ with $5t-1=pu$, and cancellation yields $xu=t+k$. Consequently

$$ Fu=5k+1,\qquad k\mid x^2,\qquad z/y=pk/x=5pk/(p+F). $$

For the middle claim, $k\mid tx$ and $t=xu-k$ imply $k\mid ux^2$. Now $\gcd(k,u)=1$ follows from $Fu=5k+1$. Conversely, if $F,u,k>0$, $0<x<p$, $F=5x-p$, $Fu=5k+1$, $k\mid x^2$, and $t=xu-k\ge k$, then $5t=pu+1$, $k\mid xt$, and $y=xt/k,z=pt$ give an ordered solution with $p\nmid y$. The quotient condition $t\ge k$ ensures $x\le y$, and $y\le z$ follows from $x<p\le pk$. Because $p\nmid x$ and $p\nmid t$, it cannot divide their divisor $y$.

## Sharp uniform inequality

The bound $F\le5k+1$ implies $z/y\ge5pk/(p+5k+1)\ge5p/(p+6)$. For $k\ge2$ the first fraction is at least $7/2$ when $p\ge7$. When $k=1,p\ge14$, the second fraction suffices. For $k=1,p=7,11,13$, use the integral bound $x\le\lfloor(p+6)/5\rfloor$. Thus $2z\ge7y$ for every admissible triple with $p\nmid y$, and $p=7,x=2,y=6,z=21$ attains equality.

For primes $p\equiv4\pmod5$, the stronger general bound $z/y\ge 5p/(p+6)$ is attained. Choose $F=6,u=k=1,x=(p+6)/5,t=(p+1)/5$. This gives the sharp asymptotic constant five on that progression as well.

## Registered 25-mask inputs

Suppose in addition that $p\equiv1\pmod{278460}$ and that the registered masks accept $p$. For $1\le k\le24$, the conditions $F\mid5k+1$ and $F\equiv4\pmod5$ leave exactly twelve pairs. The rows $(3,4),(7,4),(7,9),(15,4),(15,19)$ are excluded modulo 3 or 7 since each relevant prime divisor of $k$ divides $x$, hence divides $p+F$. The row $(16,9)$ requires $4\mid x$ because $16\mid x^2$, whereas $p+9\equiv2\pmod4$. The other six pairs are $(11,4),(11,14),(19,4),(19,24),(23,4),(23,29)$. Respectively, they require residues $7,8\bmod11$, $15,14\bmod19$, and $19,17\bmod23$. All six bits vanish in the three registered masks 1594, 7558 and 4178. Thus $k\ge25$ for these registered local assumptions.

The attached exact integer sweep excludes every $26\le k<110$ by the same local congruence test. At $k=25$, the only possible offsets are 9 and 14. Every admissible registered triple with $p\nmid y$ therefore satisfies

$$ (p+14)z\ \ge\ 125py. $$

For $k=25$, use $F\le14$. For $k\ge110$, monotonicity gives $z/y\ge550p/(p+551)\ge125p/(p+14)$ when $425p\ge61175$, i.e. $p\ge144$. The first positive integer in the registered 278460 progression above one already exceeds this threshold. Two prime examples attaining equality have $p=2882403784261$ and $6948891609661$, $F=14,u=9,k=25$. The examples satisfy all 25 masks and the progression.

The companion Lean module covers the largest-denominator theorem and the factor-pair characterization. The sharper inequalities use the additional normalization by $k$. The computational receipts below record independent integer arithmetic.
