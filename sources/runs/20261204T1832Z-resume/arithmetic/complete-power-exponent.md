# A reciprocal-weight bound from prime divisors of the exponent

Suppose 4φ(m)−3m=1. The raw root weight equals W(m)=1/log²(8φ(m)). For every fixed ε with 0<ε<2, the following class has finite total W: all actual m admitting integers V≥2 and d≥2 for which

    3m+1=V^d,       V≤d^(2−ε).

The exponent need not be maximal. Equivalently one may take the maximal exponent, since replacing a representation by the primitive base decreases V and increases d. There is no upper bound on the odd part of φ(m) or the number of non-Fermat divisors of m. The result is a bound for the specified class, without any assertion that it contains infinitely many actual solutions.

## A prime-divisor witness for every odd prime in the exponent

The number V is even because 3m+1=4φ(m). We show rad(d)|V. The case of 2|d follows from evenness. For any odd prime q|d, put S=1+V+⋯+V^(q−1). This integer divides V^d−1=3m. It exceeds q since V≥2. If q|S, Fermat's little theorem gives V≡1 mod q: for V≢1 one has S≡(V^q−1)/(V−1)≡1 mod q. For V≡1 mod q write V=1+qb. Binomial expansion modulo q² gives S≡q+qb q(q−1)/2≡q mod q². Hence S has a prime divisor p different from q whether or not q|S. Since p|S it does not divide V; also p cannot divide V−1, which would imply p|q. From p|V^q−1 we obtain ord_p(V)=q and q|p−1. In particular p≠3 because q is odd. Consequently p|m, and q|p−1|φ(m)|V^d shows q|V. This argument includes q=3; since 3∤V (as V^d≡1 mod 3), it additionally excludes 3|d. No primitive-divisor existence theorem is needed.

## Summation over unrestricted odd parts in this class

Write r(d)=rad(d). For a fixed d, every admissible V is a multiple of r(d), so at most d^(2−ε)/r(d) bases occur. Each pair (V,d) determines m uniquely, and counting multiple representations separately only enlarges an upper bound. Since 8φ(m)=2V^d and V≥2, each weight is at most (d log 2)^(−2). Thus the total is bounded by

    (log 2)^(−2) ∑_(d≥2) 1/[d^ε r(d)].

This Dirichlet series converges for every ε>0. Its nonnegative Euler product, first taken over a finite prime set, has local factors 1+p^(−1−ε)/(1−p^(−ε)), whose excesses above 1 sum to a finite number. Monotone convergence then gives the full series bound. By contrast, simply counting up to d^(2−ε) arbitrary bases loses the factor r(d), which is the contribution from the exact totient equation.

This establishes an aggregate estimate in a class extending to unrestricted odd parts. Its sufficient hypothesis requires a growing exponent when the base grows. It gives no bound when 3m+1 has bounded maximal exponent and its primitive base grows, or for other unrestricted solutions. It does not close the full root series or Erdős problem 50. This elementary proof is on paper and has no Lean certificate.
