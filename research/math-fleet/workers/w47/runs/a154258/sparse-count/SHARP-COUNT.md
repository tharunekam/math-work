# Counting the distinct represented integers in an unsupported residue class

Fix a positive modulus $M$, a residue $r$, and a positive Fibonacci period $d$ modulo $2M$. Let $A(X)$ count the distinct integers up to and including $X$ in class $r$ that satisfy the registered A154258 representation predicate. An unsupported class has no admissible Fibonacci shift with residual coprime to $M$. Every prime summand in such a class therefore divides $M$.

Let $D$ count triples $(p,i,j)$ with $p$ an odd prime divisor of $M$, $0\le i,j<d$, at least one of $F_i,F_j$ odd, and $p+F_i+F_j^2\equiv r\bmod M$. Write $\phi=(1+\sqrt5)/2$. The coefficient for the distinct-integer count is

$$
A(X) = \frac{D}{2d^2(\log\phi)^2}(\log X)^2 + O_{M,r,d}(1+\log X).
$$

The threshold in the Lean statement is $X\ge F_{2d(M+5)+4}$. A table with $D=0$ gives an empty represented class at every height by the exact table identification. The hypothesis that a class is unsupported remains conditional.

## From index counts to numerical cutoffs

* An aligned $2dk$-by-$dk$ index rectangle contains exactly $2Dk^2$ tagged triples. Removing rows or columns with index below two costs at most $6(M+1)dk$ triples.
* Eight Fibonacci steps multiply a term by at least sixteen. Also $F_t^2-F_{2t-2}=F_{t-2}^2$ and $F_{2t-1}-F_t^2=F_{t-1}^2$. These identities give a sharp factor $9/8$ separating distinct indexed Fibonacci terms and squares when the indices are at least three.
* With remainders $p\le M$, triples are injective whenever both indices are at least $8M+5$ and $\lvert s-2t\rvert\ge10$. The two short index strips and the nineteen-wide diagonal have only linearly many pairs. Together with the two removed initial indices, the loss in the aligned rectangle is at most $(M+1)dk(32M+64)$.
* Put $H_k=F_{2dk+4}$. For $H_k\le X<H_{k+1}$ and $k\ge M+5$, the aligned $k$-rectangle fits inside the numerical cutoff, and every admissible representation up to $X$ fits inside the aligned $(k+5)$-rectangle. Consequently
  $$
  2Dk^2-(M+1)dk(32M+64)\le A(X)\le 2Dk^2+D(20k+50).
  $$
* The identity $\phi F_{n+1}+F_n=\phi^{n+1}$ gives $\phi^n\le F_{n+2}\le\phi^{n+1}$. The height interval implies $k\le \log X/(2d\log\phi)\le k+3$. Replacing $k$ in the quadratic main term therefore changes it by at most a constant times $1+\log X$.

`through_table_eq` in `ExactClass.lean` proves that the finite-table sumset equals `representedThrough M r X` at every cutoff.
