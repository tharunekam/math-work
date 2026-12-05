# Independent review of the cyclotomic norm argument

Reviewed December 5, 2026 UTC. The seventh-character manuscript reviewed had SHA-256 5557b54a6a1d0c0caaeee3a380ec8a6eee4db52004eddf906346f337acadf5f8.

The quadratic algebra over $\mathbb Z/\ell^2$ is free of rank two because its relation is monic. Its reduction is a field because $z\notin\mathbb F_\ell$ when $\ell\equiv-1\pmod7$ and $z$ has order seven. The inverse of $Z$ is $T-Z$, so conjugation is well defined and commutes with reduction. If the product of conjugates vanishes modulo $\ell$, one vanishes in the field, hence both do. Their product therefore vanishes in the algebra modulo $\ell^2$. The integer base ring injects by freeness. This proves the claimed local obstruction.

For each retained $\ell$, $1-\beta(T)$ is nonzero modulo $\ell$. Of the $\ell$ lifts modulo $\ell^2$ of this unit, exactly one annihilates $K-1+\beta(T)$ modulo $\ell^2$. The other $\ell-1$ are forbidden. The relative exclusion is $1/\ell$ among prime residue classes; the fixed-modulus prime number theorem and CRT apply after additionally fixing the prescribed class modulo 7 or 21.

The apparent case $\beta=1$ is automatically excluded by balance. Substituting $t=2$ in the real cubic modulo seven is legitimate since $F(2)=7$. All four allowed summands map to $2$, so their balanced signed sum maps to $0$. This excludes $\beta=1$ independently of the cardinality.

## Extension to all prime cardinalities

The same balance observation works for every fixed odd prime $p$ dividing $K(K-1)+1$: the homomorphism $\mathbb Z[\zeta_p]\to\mathbb F_p$ with $\zeta_p\mapsto1$ sends each antipodal pair to $2$, hence sends $\beta$ to zero. For any bounded defect there are just finitely many possible real cyclotomic integers $\beta$. None equals one.

For $\ell\equiv-1\pmod p$, the primitive $p$th roots $z$ in $\mathbb F_{\ell^2}$ have $z^\ell=z^{-1}$. Their traces $z+z^{-1}$ give $(p-1)/2$ distinct roots in $\mathbb F_\ell$ of the monic real cyclotomic polynomial $F_p$. Indeed equal traces identify inverse pairs. Each root lifts modulo $\ell^2$. The polynomial identity $\Phi_p(Z)=Z^{(p-1)/2} F_p(Z+Z^{-1})$ supplies exactly the same quadratic quotient map. Discard the finitely many $\ell$ dividing the field norm of $\beta-1$ and the ramified primes. The forbidden class argument applies verbatim. For each fixed $p\equiv1\pmod6$, the subset of primes $K$ for which $p\mid K(K-1)+1$ and some ruler has defect at most a fixed $R$ therefore has density zero.

To remove the need for a specified divisor, take finitely many primes $p\equiv1\pmod6$. There are two unit roots of $X^2-X+1$ modulo each $p$, the two primitive sixth roots. By CRT and the prime number theorem in fixed progressions, the relative density among primes $K$ avoiding all these divisors of $K(K-1)+1$ is $\prod_p(1-2/(p-1))$. The reciprocal sum of these primes diverges. The finite union of the exceptional bounded-defect sets has density zero, while the avoidance bound tends to zero as the finite set increases. Thus, for each fixed $R$, a relative density-one set of **all prime cardinalities** forces defect above $R$ in every admissible ruler. Singer's deletion supplies an admissible ruler for every prime cardinality.

This obstruction concerns the number of repeated residue classes. A bound relating those repeats to the length of the empty arc would be needed to deduce an upper bound for the original extremal Sidon problem.
