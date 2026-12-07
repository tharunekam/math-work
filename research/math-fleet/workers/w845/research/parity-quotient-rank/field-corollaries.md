# Rank over each field and ordinary scalar recurrences

The eighteen translates in the main result have full column rank separately over the fields of orders 65521 and 1000003. Indeed, for a nonzero relation in either field, both polynomial coefficients have the same order of vanishing at zero since both series are units. After stripping that common power, the proof of the rank conclusion uses exactly the finite tests made in that same field. Thus each field individually proves rational full rank as well. The Hadamard bound in the main note additionally certifies the normalized rational-approximation exclusions at their earlier, degree-specific horizons.

There is an equivalent matrix on the unseparated raw signs. Its rows are the odd positive degrees $n=1,3,\ldots,59$, columns are $j=0,\ldots,17$, and entries are $a_{n-j}$, where $a_0=1$ and $a_k=0$ for $k<0$. For $j=2i$ these are the columns of $t^i B$, and for $j=2i+1$ the columns of $t^i A$. This $30\times18$ matrix therefore has rank 18 over both fields.

In particular the first raw word through degree 59 cannot obey a homogeneous ordinary constant-coefficient recurrence of order $r\le9$ starting at its usual index $r$. Such a recurrence would give
$$H(x)F_1(x)=G(x)\pmod{x^{60}},\qquad H(0)=G(0)=1,\quad\deg H\le r,\quad\deg G<r.$$
Multiply by $H(-x)$ and put $M(x)=G(x)H(-x)$. The denominator $H(x)H(-x)$ is even; $\deg M\le2r-1$. Its even and odd components have degree at most $r-1$ and form a rational approximation to $B/A$ through order 29. The even component has constant 1, contradicting the degree-eight exclusion. The argument works over the rationals and over either tested finite field.
