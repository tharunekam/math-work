# A relative bound when the Euler exponent is one

**Theorem.** Let `k>=3` be odd and let three distinct primes satisfy
`k sigma(n)=(k+1)n+k-1` with `n=p^a r^b q`, where the ordinary primes
satisfy `p<r` and the ordinary exponents are positive even integers.
Then `b<=2a+2`. If `a=2`, then
`b` is one of `2,4,6`; if also `b>=4`, then `q>r`.

Write `N=k+1`, `H=sigma(p^a)`, `P=kH`, and

`B=N p^a(r-1)-Pr`.

All primes exceed `k`, so `k<=p-2` and

`P <= (p-2)(p^(a+1)-1)/(p-1) < p^(a+1)-1`.

The cofactor defect `D=N p^a r^b-kH sigma(r^b)` is positive and satisfies

`D(r-1)=B r^b+P`.

The integer `B` is nonzero, since modulo the prime `r` it is `-N p^a`,
and `r>p>N`. If `b>=a+2`, then `B<0` would give
`D(r-1)<=-r^b+P<0`. Thus `B>=1` in this case.

Clearing `r-1` in the original hyperperfect equation gives the identity

`r^b(Pr-qB)=P(q+1)+(k-1)(r-1)>0`.

Its positive integer factor `Pr-qB` is at least one, and `B>=1` implies
`q+1<=Pr`. Consequently

`r^b <= P^2 r+(k-1)(r-1) < p^(2a+2) r`.

For the strict last inequality, `P<=p^(a+1)-1` and
`(p^(a+1)-1)^2+(k-1)<p^(2a+2)`. Therefore
`r^(b-1)<p^(2a+2)<r^(2a+2)`, giving `b<=2a+2`. When `b<a+2`, the
same conclusion is immediate.

Now assume `a=2`, `b>=4`, and, towards a contradiction, `q<r`. Since
`q,r` are distinct odd primes, `q+1<r`. The same identity gives

`r^b < (P+k-1)r < p^3 r < r^4`,

because
`P+k-1=k(p^2+p+2)-1 <= (p-2)(p^2+p+2)-1 = p^3-p^2-5 < p^3`.
This contradicts `b>=4`, establishing `q>r`.

The result covers either sign of the earlier parameter
`d=(k+1)(p+r-1)-pr`. It leaves unbounded primes and multipliers, and does
not establish the full conjecture. No priority or formal-verification
claim is made.
