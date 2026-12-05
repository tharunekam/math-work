# Fixed binary cubics with a gap of at most six

Let $d=1+2^a+2^{a+b}$ with $a,b\ge1$. If $\min(a,b)\le6$ and $d\ne13$, the derivative of $x^d$ assumes one value on six distinct inputs in every sufficiently large binary field. The result holds in every degree $m$ with $2^{m/2}\ge2(d-3)^2(d-5)+9$. Here $13$ is Kasami. Gaps one to three were settled in the [Pell reduction](../FIXED-GAP-PELL.md) and its references. This packet resolves the next three entire infinite families.

| Fixed gap | Exceptional prime set | Squarefree radicands | Exceptional indices | Largest index | Upper and lower certificates | Seed certificates |
|---:|---|---:|---:|---:|---:|---:|
| 4 | 2, 3, 5, 7, 11 | 31 | 49 | 19601 | 96 | 10 |
| 5 | 2, 3, 5, 7, 11, 13 | 63 | 83 | 246401 | 163 | 11 |
| 6 | 2, 3, 5, 7, 13 | 31 | 47 | 8749 | 90 | 16 |

The seed checks include degrees up to 43. Their role is to certify the folded-curve transfer over prime extensions, reducing the remaining bit positions to smooth neighbors. The two exponents at each fixed gap are $1+(2^g+1)2^x$ for $x\ge1$ and $2^g+1+2^x$ for $x>g$. In each table row the seeds are $2^g+3$ and $2^{g+1}+3$. The Hasse bound covers the large primes. The data cover every omitted smaller prime outside the displayed exceptional prime set. Every residual upper or lower witness then passes the coprime constant-degree check for its actual (possibly very large) exponent.

Run `python3 verify.py gap-4.json gap-5.json gap-6.json`. The verifier recomputes the entire Pell candidate set, the elementary prime sieve, Rabin's irreducibility test for each binary field modulus, the positive exponent representative, the six distinct original inputs, and the nonzero formal derivative at every input. It independently replayed 2,316 physical-input checks. Numbers stored as decimal strings are parsed as integers; the largest fields in the seed stage do not require a field-element table.

## An explicit general bound on the bit positions still requiring computation

For every fixed $g\ge2$, put $B=6g+9$, $M=4^B$, and
$$F(g)=(2M+2)^{(8M+2)(2B(B+1)+3)}.$$
The two families above have binary three-pair components at **every** $x>F(g)$. This bound does not require searching any finite field. Consequently any cubic with $a,b\ge2$ and $\max(a,b)>F(\min(a,b))$ has the same six-input property in every field satisfying the stated Hasse bound.

Indeed $B$ exceeds twice the base-two logarithm of the larger seed's Hasse threshold and exceeds every prime divisor of $g(g-1)(g+1)$. For a failure both neighbors $x-1,x+1$ are consequently supported on primes $\le B$. Write $x^2-1=DY_n^2$ where $D$ is squarefree and $X_n+Y_n\sqrt D=\epsilon^n$ for the fundamental norm-one Pell unit $\epsilon$. The nuisance case $x=1$ is covered by its seed. Each rank $h_p$ in the prior proof is at most $p+1$. For $p\nmid2D$, this follows from the orders $p-1$ and $p+1$ of the split and inert norm-one groups. At a ramified prime, including two, the units modulo the scalar subgroup are represented by $1+u$ with $u^2=0$ and have exponent dividing $p$.

If $Y_n$ has no other prime factors, the valuation bound gives
$$Y_n\le n\prod_{p\le B}Y_{h_p}<n\epsilon^{B(B+1)}.$$
On the other hand $Y_n\ge Y_1\epsilon^{n-1}\ge\epsilon^{n-1}$ by the geometric-sum expression for $Y_n/Y_1$. Since $\epsilon>2$, these inequalities imply $n\le2B(B+1)+3$.

The elementary primorial bound $\prod_{p\le B}p\le4^B$ gives $D\le M$. For completeness, primes in $(j+1,2j+1]$ divide $\binom{2j+1}{j}\le4^j$; induction on the endpoint proves the bound, as even integers greater than two contribute no new prime. In the ordinary continued fraction for $\sqrt D$, the reduced complete-quotient pair satisfies $0\le P\le\sqrt D$ and $1\le Q\le2\sqrt D$. There are at most $4D$ possibilities. The least positive norm-one solution occurs by two full periods, and each partial quotient is at most $2\sqrt D$. The convergent recurrence therefore gives $\epsilon\le(2\sqrt D+2)^{8D+2}$. Combining this with the bound for $n$ yields $x<F(g)$. For the last assertion use the upper-gap family if $a\ge b$, and the lower-gap family with $x=a+b$ if $b\ge a$.

This doubly exponential bound only limits the exceptional bit positions. Exact computation for a particular gap uses the much smaller rank and valuation bounds tabulated in the underlying Pell method.
