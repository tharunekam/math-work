# Repeating arbitrary run lengths

The preceding quadratic-digit argument applies to each initial run length $a\ge2$ and repeated run length $\ell\ge2$. Form an exceptional shape from this initial run and $q\ge1$ more runs of length $\ell$, with precisely one absent index between runs. Its width is $w=a+qk-1$, where $k=\ell+1$. In the window $R\ge w+1$ all sufficiently large $q$ are excluded, effectively, with unrestricted ordinary support. For all 310 choices $2\le a\le32$, $2\le\ell\le11$, the exact certificate excludes **every** $q\ge1$ in this window. The exceptional cardinality is $a+q\ell$ and need not be bounded.

Put $B=2^k$ and $X=2^a$. The low $a+qk$ bits of the finite exceptional mask agree with those of the odd-denominator fraction $n=-1+X/(B-1)$. The infinite bit string contains every bit except the missing positions $a+jk$, $j\ge0$. Thus $b(n)=-1/3+X^2/(B^2-1)$. After multiplication by three the initial run loses its second bit, the other runs each lose their first bit, and every carried bit fills the vacant second position of its run. Summing squares of those bit weights gives $b(3n)=-13/3+5X^2/(B^2-1)$. These geometric series are identities modulo every power of two. Therefore the limiting quadratic coefficient is

$$
 C=-\frac{16}{3}+\frac{6X}{B-1}-\frac{X^2}{B^2-1}-\frac{3X^2}{(B-1)^2}.
$$

The low $a+qk$ bits of the finite quadratic coefficient agree with those of $C$. As in QuadraticDigits.md, at least $q$ set bits force enough ordinary weights to overcome all $q$ carry losses and exclude a collision.

## Positive digit drift

Write $C=K/D$ in lowest terms with $D>0$. Set $T=B^2$. Then $D$ divides $(B-1)^2(B+1)$, since $3$ already divides $B^2-1$. If $p^e$ exactly divides $B-1$ for an odd prime $p\ne3$, the last summand of $C$ has valuation $-2e$, strictly smaller than the other terms, and hence $p^{2e}$ exactly divides $D$. For $p=3$ and $e\ge2$, the corresponding valuation is $1-2e$, again strictly smaller. For $p=3,e=1$ all valuations are at least $-1$. Primes from $B+1$ have exponent in $D$ at most their exponent in $T-1$. Thus
$$
 L=D/\gcd(D,T-1)=(B-1)/\gcd(3,B-1).
$$

For the base-$T$ digits of $K/D$ iterate the signed integer state $v\mapsto(v-Dd)/T$ from $v=K$, with $d=(v/D\bmod T)$ chosen in $[0,T-1]$. After finitely many steps the state belongs to $(-D,0)$: positive states decrease until nonpositive; states below $-D$ increase until at least $-D$, and neither $0$ nor $-D$ is reached since each state stays coprime to $D>1$. Inside this interval the residue modulo $D$ determines the state. Its evolution modulo $D$ is multiplication by $T^{-1}$. Because $(T-1)^2$ is divisible by $D$, one has $T^{-j}\equiv1-j(T-1)\pmod D$. Consequently there are exactly $L$ states in one period, and their numerators form a complete coset modulo $G=\gcd(D,T-1)$ inside $(-D,0)$. As an unordered set, their $T$-digits are an arithmetic progression of length $L$ modulo $T$ with unit difference $G/D=L^{-1}\bmod T$.

The binary popcount of all digits in this period is strictly greater than $2L$. For $k\ge8$ one has $L\ge85$. In the lowest six binary positions, each of the full blocks of $2^{i+1}$ progression terms contributes exactly $2^i$ ones in bit $i$. Hence the sum is at least $\sum_{i=0}^5 2^i\lfloor L/2^{i+1}\rfloor>3L-63>2L$. For $k=5,7$ we have $L=B-1$ and the low $k$ bits cover all but one residue modulo $B$, contributing at least $k(B/2-1)>2L$. The remaining cases $k=3,4,6$ have respectively $(T,L)=(64,7),(256,5),(4096,21)$. Directly checking all $T$ possible initial digit shifts gives minimum aggregate popcounts $18,16,120$, exceeding $14,10,42$. These small checks require no parameter $a$.

Each increase $q\mapsto q+2L$ adds a full period of $2kL$ bits to the inspected prefix after the preperiod. Therefore the surplus of forced extra weights above $q$ has strictly positive drift on each residue class modulo $2L$. This proves the effective eventual exclusion for every fixed $a,\ell$.

## All repetitions in the checked rectangle

periodic_families.js reduces the rational coefficient exactly using integers, detects the whole state cycle, checks its length and popcount, and explicitly tests the transient and every phase of $q$ modulo $2L$. A phase with a negative initial surplus is retained in an exact list until its positive drift offsets the deficit. periodic-family-certificate.json records each pair and its complete list of failures of this sufficient digit test. All 310 lists are empty. This proves the all-repetitions statement in the first paragraph, including arbitrarily many close gaps. No individual ordinary support is searched.

The same program can be used for larger specific parameters. The general eventual result follows from the denominator and digit-count arguments above.
