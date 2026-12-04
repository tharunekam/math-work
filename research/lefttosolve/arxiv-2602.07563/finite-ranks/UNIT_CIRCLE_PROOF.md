# An exact all-rectangle unit-disk test beyond rank ten

At rank **eleven**, the triangular matching numerator has no zero on the **closed** normalized disk, for every pair of **real** dimensions at least eleven. In particular the original exponential matching integral is nonzero throughout its catalog disk for all integer dimensions at matching rank eleven, by the physical recurrence identity. This is an exact computational mathematical proof. The C++ checker is not a Lean verdict. No assertion of priority or of a sharp radius is needed.

## What is computed

Write $d=k(k-1)/2$, $s=k(k+3)/2$, $u=kz/(mn)$. At node $(i,j)$ let $h=n-k+i$; the off-diagonal pivot is $(m-j)h-(i-j)z$, and the diagonal pivot is $h$. Let $Q$ be the product of all off-diagonal pivots, $H$ the product of the $k$ diagonal pivots, and $P=Q L_{kk}$. For the fixed rank construct a candidate polynomial in $M=m-k$, $N=n-k$ and $u$ for
$$ V=k^d P(m,n,mnu/k)/(mn)^k. $$
The normalization is positive for real feasible dimensions. The algorithm proves that its interpolant is this polynomial, rather than relying on an extrapolation or an assumed degree bound for the normalized expression.

The integer evaluator scales **every** pivot and edge by $k$ and substitutes $z=mnu/k$. At each cell all live predecessor numerators share the product of the preceding pivots as a common denominator. Form the new numerator using the literal incoming edges, then multiply the old live numerators by the new pivot to bring them to the same denominator as the new cell. For the terminal cell the denominator is $k^s H Q$ and its numerator is $k^s H P$. On every sample board the implementation checks the nonzero constant term against the complete product of pivot constant terms. The primitive normalization of the coefficient vector is restored uniquely via this constant term. All sign calculations use GMP integers.

Interpolate in $M,N$ on the grid $0,\ldots,d$, using forward differences and the falling-factorial basis, separately for each power of $u$. Every division is checked exact. Then verify the proposed polynomial on the **larger determining grid** $0\le M\le2s$, $0\le N\le s$. To see why this is conclusive, restore the factor $k^{s-d}H(mn)^k$ and compare to the raw terminal numerator. Every raw nodal pivot and edge has degree at most 2 in $m$ and 1 in $n$. By the common-denominator construction each intermediate numerator after $t$ cells therefore has coordinate degrees at most $(2t,t)$. The candidate after restoring the factor has degrees at most $(d+k,d+2k)$; $d+2k=s$. Thus equality on this Cartesian grid proves polynomial identity, coefficient by coefficient, by the ordinary univariate root bound in each variable. At each board the comparison is of the entire univariate polynomial: the evaluator explicitly rejects any nonzero coefficients above degree $d$.

## Certifying the full circle and its interior

Set $A(t)=(t+1)^d V(M,N,(t-1)/(t+1))$. This has integer coefficients in all three variables. For each $j=0,\ldots,d-1$, compute the complete coefficient polynomial $[y^{2j}]A(iy)A(-iy)$ in $M,N$. All $(2d+1)^2$ coefficients of each polynomial are strictly positive, including its constant term. Odd powers vanish. The last coefficient is the square of $[t^d]A(t)$, so is nonnegative. Consequently $|A(iy)|^2>0$ for every real $y$ and every $M,N\ge0$. The coefficient $[t^d]A(t)=V(M,N,1)$ has strictly positive coefficients in every position as well. This checks the one point of the circle missed by $u=(iy-1)/(iy+1)$. No roots cross that circle as dimensions vary.

For the square anchor, apply strict Schur descent to the primitive real integer coefficient vector of $V(0,0,u)$. With $a,b$ its constant and leading coefficients, every step checks $|a|>|b|$ and replaces $p$ by $a p-bp^*$, where $p^*(u)=u^{\deg p}p(1/u)$. The degree falls. Any boundary zero of $p$ would persist; starting from the final nonzero constant hence excludes boundary zeros. On the boundary $|a p|>|b p^*|$, so Rouché preserves the interior count, which is zero. The argument principle and connectedness of $M,N\ge0$ now yield the stated full continuum result. Each original denominator is nonzero in the open disk: $i\,n\le k(n-k+i)$ and $m(i-j)\le i(m-j)$ for $k\le m,n$ ensure its normalized slope is at most one. Boundary numerator nonvanishing never claims convergence of the physical integral beyond its disk.

The packed integer multiplication is exact: if $S$ is the sum of the absolute integer coefficients in all the transformed input polynomials, no recovered signed bivariate coefficient exceeds $S^2$ in magnitude. The checker chooses a radix strictly greater than $2S^2$ and a row stride $2d+1$ before convolution, so distinct monomials do not overlap or carry between signed digits. Every minimum recorded in the output is over the **entire** coefficient rectangle; a single nonpositive coefficient aborts the program.

## Reproduce

Both source files must be in the same directory. Run:

```sh
g++ -O3 -std=c++17 uniform_rank.cpp -lgmpxx -lgmp -o uniform_rank
./uniform_rank 11
```

The [rank-eleven receipt](RANK11_UNIT_CERTIFICATE.txt) records 12,090 determining boards, 677,655 positive circle coefficients, 3,136 positive coefficients at the exceptional point, and the passing Schur anchor. [uniform_rank.cpp](uniform_rank.cpp) contains the interpolation, identity test, Cayley transform and circle certificate; [finite_rank.cpp](finite_rank.cpp) supplies the raw recurrence and integer Schur descent.

The independent [rank-six replay](replay.py) checks the literal fractional recurrence at 116 test values and checks all 62,835 sorted integer boards with dimensions below 360, as a second verification route together with the quadratic-dimension theorem. Its [receipt](RANK6_FINITE_RECEIPT.json) is separate from the rank-eleven proof. None of these finite-rank results establishes the claim simultaneously for every rank.
