# Effective fixed-arity reduction to singleton tails

For a decimal fixed point of the original ascending prime-factor encoding, let $r\ge1$ be its number of distinct prime factors. Write the factors $p_i^{e_i}$ in their original order and put $B_r=15\cdot100^{r-1}$. Then every exponent is at most $8r-1$ and every prime occurring at least twice is strictly less than $2B_r$. If the greatest prime is repeated, the original integer satisfies
$$n<B_r\big[2 B_r(8r-1)\big]^r.$$
In particular, every larger fixed point of the same arity ends in the decimal digit one and is coprime to ten.

For fixed $r$, these estimates give a finite effective list of possible prefixes ending at the last repeated prime. All factors after this prefix are singletons. This conclusion applies to unrestricted fixed points and imposes no polynomial assumption.

## Decimal budget

Let $D(x)$ be the least power of ten strictly above the positive integer $x$. The encoded integer is strictly smaller than
$$(p_1+1) D(e_1)\prod_{i=2}^r D(p_i)D(e_i).$$
All digits following the first prime form a suffix smaller than its complete place value. Using $D(x)\le10x$ and $(p_1+1)/p_1\le3/2$ therefore gives
$$\prod_i p_i^{e_i-1}/e_i < B_r.$$
Every factor on the left is at least one, since $p^{e-1}\ge2^{e-1}\ge e$. Each individual factor must therefore be strictly less than $B_r$.

For $r=1$, the inequality $2^{8r-1}\ge (8r)B_r$ is $128\ge120$. Increasing $r$ by one multiplies the left by 256 and the right by $100(r+1)/r\le200$. Also $2^{e-1}/e$ is nondecreasing for positive $e$. Thus $e\ge8r$ violates the budget. For $e\ge2$, the same monotonicity of $p^{e-1}/e$ gives $p/2\le p^{e-1}/e<B_r$. If the greatest prime is repeated, all $p_i<2B_r$; inserting these prime and exponent caps into $n<B_r\prod_i p_i e_i$ gives the displayed bound.

A squarefree factorization cannot be fixed. The first encoded block $10p_1+1$ exceeds $p_1$, and appending $(p_i,1)$ multiplies the accumulated value by more than $p_i$. Thus there is a last repeated prime. Before or at that prime, every prime is below $2B_r$ and every exponent at most $8r-1$. Listing the increasing primes and exponents under these bounds gives finitely many prefix candidates. The suffix consists exclusively of primes of multiplicity one.

## Consequence for parametrizations

Suppose a family with at most $r$ distinct factors consists of fixed points tending to infinity. Pass first to a fixed arity and the same prefix from the finite list. Successive extraction among the finitely many remaining prime coordinates gives a subsequence with each such prime constant or tending to infinity. In increasing order, all constant primes precede the growing primes. There must be at least one growing prime. Move the constant singleton primes into the fixed nonempty prefix.

The denominator obstruction in the companion note now applies whenever the growing primes admit rational functions in a common power of ten and their place values are positive-degree monomials in that parameter. Consequently a bounded-arity rational family with only terminating-decimal constant terms cannot contain infinitely many fixed points with this parametrization, even when its originally specified exponents and prefix were allowed to vary. The three auxiliary Lean lemmas in FixedArityBounds.lean state the numerical threshold, its extension to all larger exponents, and the separate lower cost of a repeated prime. The connection with the original decimal coding in this note is an ordinary integer proof.
