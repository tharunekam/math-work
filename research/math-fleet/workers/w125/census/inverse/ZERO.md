# Every triangular input with zero digit-difference output

The exact pairs $(n,T(n))$ are **$(0,0),(1,1),(2,3),(3,6),(10,55),(11,66),(36,666)$**. Zero output means every adjacent pair of digits is equal, including the vacuous case of a one-digit input. Therefore the positive inputs are precisely the positive decimal repdigits that are triangular. Christian Hercher and Karl Fegert proved the global six-value classification in *Triangular Numbers With a Single Repeated Digit*, Journal of Integer Sequences **28** (2025), Article 25.2.1, Theorem 1. Their paper identifies the incorrect square-suffix assertion in the earlier proof of Ballew and Weger. The extra input 0 follows directly from $T(0)=D(0)=0$. [Corrected elementary proof](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher/hercher33.pdf)

The common inverse-census program was run at $j=0$, starting digit $b=1,\ldots,9$, suffix value 0 and suffix length 0. Those nine original rows are in [zero.json](zero.json). All row filters finished. There are six direct hits and no unresolved row. The independent proof below settles arbitrary lengths without requiring an analytic exponent bound.

## Independent finite check

For $h\ge1$ let $R_h=(10^h-1)/9$. If $bR_h=T(n)$, then $8bR_h+1$ is a square and
$$(3(2n+1))^2=8b\,10^h+9-8b.$$
The script checks $1\le h\le8$ directly. For $h\ge9$ the input has final digits $bb$. Its square discriminant is $88b+1$ modulo 25, a nonsquare for $b=2,3,4,7,8,9$. For $b=5$ and odd $h$ we have $R_h\equiv1\pmod{11}$. The resulting residue $8$ is a nonsquare modulo 11.

For the remaining cases write $h=2s+e$, $e\in\{0,1\}$, so $s\ge4$. The table expresses the equation as $X^2-DY^2=C$ with $Y=g10^s$. Each pair $(u,v)$ satisfies $u^2-Dv^2=1$.

| $b$ | $e$ | $D$ | $g$ | $C$ | $(u,v)$ | Modulus | Seed points $(X,Y)$ and modular orbit lengths |
|---:|---:|---:|---:|---:|---|---:|---|
| 1 | 0 | 2 | 2 | 1 | (3,2) | 35 | (3,2), length 6 |
| 1 | 1 | 5 | 4 | 1 | (9,4) | 55 | (9,4), length 10 |
| 5 | 0 | 10 | 2 | −31 | (19,6) | 56 | (3,2), (63,20), length 8 each |
| 6 | 0 | 3 | 4 | −39 | (2,1) | 12050 | (3,4), (6,5), length 30 each |
| 6 | 1 | 30 | 4 | −39 | (11,2) | 1984 | (9,2), (21,4), length 32 each |

To verify that the seeds exhaust all positive solutions, apply the inverse unit map $(X',Y')=(uX-vDY,uY-vX)$. If both coordinates are positive, $X'>0$ implies $X>vDY/u$ and hence $Y'<Y/u<Y$. Iteration ends at a positive seed with a nonpositive inverse coordinate. If $Y'\le0$, squaring gives $Y^2\le v^2C$, possible only for $C>0$. If $X'\le0$, squaring gives $DY^2\le-u^2C$, possible only for $C<0$. These finite bounds on $Y$ suffice to produce exactly the seeds in the table using integer square roots.

The checker then iterates the forward map $(X,Y)\mapsto(uX+vDY,vX+uY)$ modulo the indicated modulus until the initial state returns. Separately it enumerates all residues of $g10^s$, starting at $s=4$ and multiplying by ten until repetition. In each seed orbit its second-coordinate residues and the power residues are disjoint. This rules out every remaining length. The small modular tests reproduce the strategy of Hercher and Fegert. The script derives the seeds, cycles and target residues directly.

~~~sh
python3 verify_zero.py | diff - zero-pell.json
~~~

The [independent checker](verify_zero.py) uses Python's standard library. The [five verified orbit calculations](zero-pell.json) record all seeds, periods and final witnesses.
