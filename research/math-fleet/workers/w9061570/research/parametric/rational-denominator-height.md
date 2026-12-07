# Rational denominator bounds for any number of final singleton primes

Let a nonempty fixed prime-factor prefix have product $P$ and original decimal encoding $C$. Suppose there are $s\ge1$ further primes, in increasing order and all with multiplicity one. Along infinitely many integer parameters $Y=10^j$ tending to infinity, suppose each of these primes is a rational function $R_i(Y)$ over $\mathbb Q$ tending to infinity, and each of its decimal place values is a fixed positive rational multiple of a positive power of $Y$. A fixed algebraic rescaling on a residue class of the widths is allowed whenever the rational descent argument in the two-prime note applies.

Write the reduced constant of $R_i$ as $a_i/b_i$ with $b_i>0$. Then
$$
P\le(10+b_s)\prod_{i<s}b_i,\qquad P\le 11\prod_{i=1}^s b_i .
$$
In particular some $b_i$ exceeds ten. Each prime dividing $P$ divides $10a_s+b_s$ or an earlier denominator $b_i$. If every constant is a terminating decimal, such a family cannot contain infinitely many fixed points.

## Proof

Use a subsequence if necessary so that all place values have the stated monomial form. A rational function over $\mathbb Q$ taking integral values at infinitely many positive integers is a polynomial. Clear rational scalar denominators and apply a Bézout identity over $\mathbb Q[Y]$ to the coprime numerator and denominator. At each integral specialization its denominator divides a fixed nonzero integer. A nonconstant denominator would grow without bound along the positive parameters. This argument also shows that after a fixed algebraic scaling, the rational function descends to $\mathbb Q(Y)$ when its specialized values are all rational: its Galois conjugates agree at infinitely many rational $Y$.

For $p=2,5$, every higher term of $R_i(10^j)$ has $p$-adic valuation tending to positive infinity. All sufficiently large prime values have valuation zero at both $p$. It follows that $R_i(0)$ is nonzero and is a unit at 2 and 5. In particular $a_i$ and $b_i$ are individually coprime to ten.

Form the polynomial identity obtained by multiplying the prime values and equating the result to the original concatenation. It holds since it holds at infinitely many distinct parameters. On evaluation at zero the final place value vanishes, leaving just $10R_s(0)+1$. Clearing denominators gives
$$P\prod_{i=1}^s a_i=(10a_s+b_s)\prod_{i<s}b_i.$$
Taking absolute values and using $|a_i|\ge1$ gives the first inequality, and $10+b_s\le11b_s$ gives the second. Divisibility by a prime of $P$ gives the stated restriction from the same integer equality.

In any genuine fixed point the leading prefix contributes $C\prod_i(10D_i)$, where $D_i$ is the decimal place value of the $i$th prime. Because $D_i>R_i(Y)$, the full positive encoding yields $P>10^sC$. The terminal digit is one, so $P$ is coprime to ten and its initial prime is at least 3. Hence $C\ge31$. If all $b_i\le10$, the upper bound on $P$ is at most $20\cdot10^{s-1}$, contradicting the lower bound. A terminating-decimal constant has only 2 and 5 in its reduced denominator. The unit condition therefore forces that denominator to equal one, giving the final assertion.

The file RationalSingletonHeight.lean supplies the integer inequalities after clearing denominators. The valuation, polynomial reduction and original encoding argument above are ordinary mathematics. The finite fixture independently solves the aggregated constant-term equation for its reduced final rational for 1,856,265 input triples, including negative numerators. This also checks the signs in the absolute-value argument.
