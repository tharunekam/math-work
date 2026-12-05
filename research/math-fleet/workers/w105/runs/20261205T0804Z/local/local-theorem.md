# Sun representations modulo integers with bounded inert support

**Theorem.** Let $m,n$ be positive integers. Suppose at most 85 distinct primes $p>3$ with $p\equiv3\pmod4$ have $p^2\mid m$. Then there are nonnegative integers $a,b,c,d,x,y$ such that
$$
n\equiv (2^a3^b)^2+(2^c5^d)^2+x^2+y^2\pmod m .
$$
The primes can be arbitrarily large, and so can their exponents in $m$. Set $L=\operatorname{lcm}(1,3,5,\dots,3001)$. The odd-base exponents can be chosen with $2\le b\le L+1$ and $0\le d<9L$. The proof uses finite integer computation and requires no Wieferich hypothesis.

## Reduction to simultaneous avoidance

Write $n=4^t n_0$, where $4\nmid n_0$. First work with $n_0$. Choose $(a,c)=(1,1),(0,1),(0,0)$ when $n_0\bmod4=1,2,3$, respectively. Write $u=4^a,v=4^c$ and $R=n_0-u9^b-v25^d$. These choices give $R\equiv1\pmod4$.

If $n_0\equiv1\pmod3$, choose $0\le d_0<9$ with $v25^{d_0}\equiv n_0-9\pmod{27}$. The residue on division by $v$ is 1 modulo 3 and 25 generates that nine-element group: $25^3\equiv19$ and $25^9\equiv1\pmod{27}$. Otherwise choose $d_0=0$. For $b\ge2,d=d_0+9z$ the 3-adic valuation of $R$ is respectively 2 or 0.

Let $P$ comprise the inert primes $p>3$ whose squares divide $m$. We will choose $b=2+i$ and $d=d_0+9z$ with $0\le i,z<L$ such that $p\nmid R$ for every $p\in P$. All probabilities below refer to uniform independent choices of these two exponent indices.

## A finite set of primes captures every small joint order

Write $h_p=\operatorname{ord}_p(9)$ and $j_p=\operatorname{ord}_p(25^9)$. Both are odd because squares have odd order at $p\equiv3\pmod4$. Also $h_p>1$. Put $T=3001$.

A prime with $\max(h_p,j_p)\le T$ divides both products
$$
A=\prod_{1\le r\le T,\ r\text{ odd}}(9^r-1),\qquad
B=\prod_{1\le r\le T,\ r\text{ odd}}((25^9)^r-1).
$$
Conversely each inert prime greater than 3 dividing their gcd has both orders at most $T$. The supplied C program computes the integer gcd of the two products and removes every power of its prime divisors by trial division using a sieve. It requires remainder 1, which proves the completeness of that list without an assumption about larger primes. There are 613 eligible inert primes. The largest factor of the gcd, including all residue classes, is 4,162,861.

For a prime outside the list, fix the exponent coordinate opposite the larger of $h_p,j_p$. The collision $R=0\bmod p$ accepts at most one residue of the remaining exponent modulo that larger order, by injectivity inside its cyclic orbit. An interval of length $L$ therefore gives collision probability at most $1/3003+1/L$, since the orders are odd.

## Density that survives any selected subset of the finite set

For a finite-set prime $p$, let $q$ be the largest prime divisor of $h_p j_p$, and write $H=q^{v_q(h_p)}, J=q^{v_q(j_p)}$. Reveal the prime-power components of $i,z\bmod L$ by increasing prime. At the $q$-stage, earlier choices are fixed. The two restricted squares then range independently and uniformly over square cosets of the subgroups of orders $H,J$ in $\mathbb F_p^\times$. Later components have no effect. This follows from CRT on the exponents, since both orders divide $L$.

Write $m_p$ for the largest number of pairs in two such cosets with any prescribed sum. The sum zero gives no pairs, because both terms are nonzero squares and $-1$ is a nonresidue. For nonzero sums the first verifier divides both cosets and the target by a square representing the first coset. This makes the first coset the subgroup itself. Multiplication by this subgroup permutes it, so it suffices to run through targets modulo this subgroup. For each target $w$, classify $w-x$ for $x$ in the first subgroup by the square coset of the second subgroup, discarding zero and nonsquares. The largest class size is the required maximum. An independent replay instead fixes the target to 1 or a nonsquare generator, lets both cosets vary, and counts pairs of coset indices. Put $f_p=m_p/(HJ)$.

Given any selected finite-set primes in a $q$-stage, the conditional fraction left is at least $1-\sum f_p$ by the union bound. This holds for every preceding choice, including $q=3$: the free second index is $z$, and its base $25^9$ already incorporates the prescribed class of $d$ modulo 9. There are 203 nonempty stages. In each stage the sum for the entire stage is less than 1. The lower bound for a selection of primes is the product of its stage bounds.

To minimize this product over all selections of exactly $s$ primes, sort the $f_p$ in each stage in decreasing order. The worst $j$-element choice in that stage takes its $j$ largest weights. Starting from $D(0)=1$, after each stage update
$$
D_{\rm new}(s)=\min_{i+j=s}D(i)\Big(1-\sum_{r=1}^j f_{(r)}\Big)
$$
over feasible counts, keeping $s\le85$. The verifier evaluates these rational numbers exactly. It obtains
$$
\min_{0\le s\le85}(s+3003D(s))
=\frac{44813683444}{523930225}>85.5336 ,
$$
attained at $s=52$. If $s$ primes of $P$ are in the finite set, there are at most $85-s$ others. The surviving fraction in the exponent box is at least
$$
D(s)-(85-s)(1/3003+1/L)>0.
$$
Indeed $L\ge3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19>10^6$ and the computed rational excess divided by 3003 exceeds $85/10^6$. Thus a single pair $b,d$ works at all primes in $P$.

## Recovering the two free squares

At 2 the odd residual is 1 modulo 4. According as it is 1 or 5 modulo 8, subtract 0 or 4 to get an odd square modulo any power of 2. An odd root modulo $2^e$, $e\ge3$, can be changed by $2^{e-1}$ to toggle the next bit of its square. At an odd prime, every residue modulo $p$ is a sum of two squares by intersecting the two sets of size $(p+1)/2$ of squares and target-minus-squares. When the target is a unit, at least one coordinate is nonzero and its invertible derivative lifts the representation to every required power. This handles all large inert primes in $P$ and all inert primes occurring only to the first power. For valuation two at 3, apply the unit argument to $R/9$ and multiply both coordinates by 3. For $p\equiv1\pmod4$ choose a square root $j$ of $-1$ lifted to the required precision. The coordinates $(R+1)/2,(R-1)/(2j)$ represent every target. Combine both coordinates by CRT and take nonnegative representatives. Finally multiply both free roots by $2^t$ and add $t$ to each exponent $a,c$.

## Size of a possible local obstruction

Every modulus that fails for any input must be divisible by the squares of at least 86 distinct primes greater than 3 and congruent to 3 modulo 4. The 86th such prime is 991. The square of the product of the first 86 has 430 decimal digits and exceeds $2.37\times10^{429}$. In particular every positive modulus below $2.37\times10^{429}$ is soluble for every positive input.

## Extensions and scope

* The proof gives the same congruence for more than 85 primes whenever the actual product of the finite-stage survival bounds exceeds the sum of the tail bounds $1/\max(h_p,j_p)+1/L$.
* Form a graph of the inert prime-square constraints, joining two when $h_p j_p$ and $h_{p'} j_{p'}$ have a common prime factor. If each connected component has at most 85 vertices, apply the theorem's avoidance step to each component separately with the same dyadic shape and $d_0$. Their respective exponent periods are pairwise coprime. CRT combines the exponent indices of the component solutions. This extension allows arbitrarily many components; the individual-box exponent bounds need not survive this final CRT.
* Fixed finite initial sets from either criterion can be supplemented by arbitrarily many ordinary inert primes $q>3$ coprime to $9\operatorname{lcm}_{p\text{ initial}}(h_p,j_p)$. Preserve the initial unit inequalities by changing $b,z$ in multiples of this period. Process supplemental primes in increasing order. At an ordinary $q$, one of $9,25^9$ has $v_q(g^{q-1}-1)=1$. Multiply the running shift period by $q-1$; it is still coprime to $q$. A collision modulo $q$ can now be moved to residual exactly $q^2\bmod q^3$, since powers of $g^{(q-1)\text{period}}$ run through all $1\bmod q$ units modulo $q^3$. A noncollision is kept. Multiply the running period by $q^2$ to protect either choice. Future supplemental primes divide none of these new factors. The asserted order follows from the binomial expansion for $1+q u$ with $q\nmid u$.

The earlier W25 finite-prime lifting argument treated arbitrary finite sets under a unit-lifting hypothesis for each inert prime, and verified ordinary behavior through a numerical bound on the prime itself. This argument uses W25's square-coset counting idea, with a different finite set, a two-coordinate tail estimate, and an exact cardinality optimization. The conclusion concerns residue classes. It does not prove nonnegative equality over the integers.

## Replay

With Python 3, SymPy, a C compiler and GMP development headers available, run `python3 verify.py` and `python3 independent.py` from this directory. The second command reads the included verification.json and checks the order and collision-table digest using a separate order search and pair-counting algorithm. To generate the receipt afresh, run `python3 verify.py --receipt verification.json`.
