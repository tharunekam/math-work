# A growing gap in the complete union of all three original prime spectra

Let H be the center bound in prescribed-small-prime-menu.md, y=⌊10⁻²⁹ log H⌋ and

    U = exp(10⁻¹¹ (log H)^(1/3)).

Select any d₀ from the 28 recorded original displacements. For every sufficiently large H there are two finite sets, one of ≫H^(1/2−4·10⁻²⁷) **genuine prime roots** m≤√H and one of ≫H^(1−4·10⁻²⁷) **odd nonsquare centers** B≤H, with all these simultaneous properties.

* At every actual square, no one of m²+3, m²+11, m²+27 has an eligible prime represented with shift F_s+F_t²≤U. Every genuine prime in the full union must be smaller than m²+27−U.
* At each nonsquare center, the **only** prime in the union across all three original inputs that has an eligible shift ≤U is B+d₀. It is genuinely prime at exactly its prescribed input. All other primes in the union are below B+27−U. Consequently it is the largest genuine prime in the entire union, and if any other such prime exists the separation is greater than U+d₀−27. For d₀=−48 its two actual labels are (10,3) and (9,5).
* At both kinds of center the three complete sets of prime witnesses are pairwise disjoint and free of the two axes. Every chosen B is congruent to every chosen m² modulo every positive integer k≤2y. The other 27 fixed least prime factors and their exact valuations agree across the comparison. At the true square the one residual m²+d₀ is also composite, with its designated least prime in (2y,3y]. Each nonsquare B has ≫log H/log log H different prime divisors in (2y,3y], each to exponent one.

This growing exclusion is directly about the registered original prime representations. Its conclusion about the true squares gives a necessary condition on any proof of those individual inputs. It leaves unrestricted existence on the square side open.

## Supplementing the original modulus

Take S=D∖{d₀} in the parent construction and use the second layer of assigned least factors from all-28-composite-at-the-comparison-square.md. Make the following common additions to both classes. For each h∈{3,11,27}, list all attainable shifts u=F_s+F_t²≤U with admissible indices and the required parity. Only odd u matters for our odd center and odd h. For each distinct d=h−u different from 0,d₀ and from the 27 already assigned low displacements, choose a fresh prime q(d)>2U+100, coprime to the previous modulus, such that −d is a nonzero square modulo q(d). Impose B≡m²≡−d mod q(d).

Uniform size and cost matter for this construction. Set K_d to 8 times the odd radical of |d|, multiplied by the smallest nonnegative power of 2 that makes K_d>2U+100. Then 2U+100<K_d≤16U+O(1) and K_d is divisible by 8 and by every odd prime divisor of |d|. For a prime q≡1 mod K_d, quadratic reciprocity gives (−d/q)=1, including both signs and the possible factor 2. Any such prime is >2U+100. Apply Maynard Theorem 3.2 at x=K_d⁸. The number of such primes is ≫K_d^(13/2), using φ(K_d)≤K_d and the cancellation of the two logarithms. There are enough choices to avoid all earlier primes. Indeed q already exceeds 3y for large H, the original M_j has O(log log H) factors, and the additional choices number O((log U)²). This argument works for each d independently with a distinct q(d). Since q(d)>|d−d₀|, the reduced prime class for B+d₀ stays reduced. The root condition is compatible because −d is a unit square.

For U large, F_n≥2^((n−2)/2) for n≥2 gives s≤2+2 log₂U and t≤2+log₂U. Thus **all three inputs together** contribute at most 60(log U)² displacements. Also log q(d)≤9 log U for large U. The total added logarithm of the common modulus is at most

    540 (log U)³ = 540·10⁻³³ log H.

Let K denote either final counting modulus. The parent upper bound therefore becomes

    log K ≤ [(370/A)+16·10⁻²⁹+540·10⁻³³+o(1)] log H.

The loss in Maynard's final counts is at most (3/2) times this coefficient, strictly less than 4·10⁻²⁷. Both H−10000 and √H exceed K⁸ eventually. Counting in the root class and in the designated reduced prime class for B+d₀, then deleting the earlier O(log H log log H) equality exceptions, gives the two stated population bounds. Every new q(d) is ≤(16U+O(1))⁸=H^o(1), whereas we retain B>H^(1/2) and m>H^(1/3). Thus each new divisor is proper for its positive residual. The zero displacement is the composite center itself. All larger shifts remain subject to the old unrestricted classification for collision and axis exclusion.

The exponent and threshold here are conservative explicit choices. The numerical CRT examples in this directory use a fixed window, as recorded in their receipts; the growing window in this theorem follows from the uniform progression bound. Maynard's primary statement is Theorem 3.2 of *On the Brun–Titchmarsh theorem*, https://www.impan.pl/shop/publication/transaction/download/product/83060#page=3 .
