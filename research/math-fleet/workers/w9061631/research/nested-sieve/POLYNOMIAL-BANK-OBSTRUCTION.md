# A prime obstruction to finite polynomial templates

Fix any positive period $P$. Consider finitely many proposed triples $x_i(k),a_i(k),b_i(k)$ for the input $n=1+Pk$. Suppose each is a polynomial with nonnegative integer coefficients and $x_i(0)>0$. There are arbitrarily large primes of this form on which none of the triples witnesses either weighted branch. The result allows offsets $5x_i(k)-n$ to vary, and does not require any proposed divisibility to hold on all inputs.

In fact the proof only needs each function $u$ to satisfy $u(k)\equiv u(0)\pmod k$. For a rule let $B=x(0)>0$, $f=5B-1$. Choose $k$ divisible by $f$ and by one tag for each proposed divisor. The tag for a positive constant term is that term itself. For a zero constant term it is $B+1$. If $a(k)$ divides $x(k)$, congruences modulo the tag force $a(0)>0$ and $a(0)\mid B$; otherwise the zero tag would give $B+1\mid B$. The same holds for $b$. Reduction modulo $f$ gives $f\mid 5x(k)-n$. Each proposed weighted numerator is congruent modulo $f$ to $a(0)+b(0)$, which lies strictly between 0 and $f$. Consequently the trial fails.

A common multiple of the finitely many periods makes the failure simultaneous for every such $k$. Pinned Mathlib's elementary cyclotomic theorem on arbitrarily large primes congruent to 1 modulo $P$ times that common multiple supplies genuine prime inputs. The theorem concerns the enumerated triples. Other divisor choices at the same denominator may succeed; the proof allows exactly that possibility.

## Arithmetic audit through 10 billion

For all primes at most $10^{10}$ other than 2 and 5, each weighted branch can use an offset at most 59, and both can use the same first denominator with offset at most 69. The universal 1260 wheel covers every eligible prime outside its one-class at offsets at most 14. Two independent computations on the remaining 1,580,011 primes agreed on both complete individual minimum-offset histograms. The first enumerates every divisor directly and sieves the indices of $1260k+1$. The second marks prime multiples in the survivor progression, computes all square-divisor residues from exponents, and tests whether the two residue targets are attained at the same $x$.

The maximum of the minimum common offset is attained just once, at $p=113333221$. Its first-branch minimum is 49 and its second-branch minimum is 19. At offset 69 use $x=22666658$, $(a,b)=(2,85213)$ for the first branch and $(1,22666658)$ for the second. The audit retains all fourteen earlier offsets and both direct outcomes at this prime.
