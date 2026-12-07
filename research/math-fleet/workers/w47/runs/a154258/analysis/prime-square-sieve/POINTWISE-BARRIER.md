# The remaining pointwise A154258 alternatives

Let n>450, m=⌊√n⌋, and call h=F_s+F_t² admissible when s,t>1 and at least one of F_s,F_t is odd. Write P(n) for an odd-prime representation of n and S(n) for an admissible prime-square representation n=m²+h. The submitted reduction uses this same square interval.

Its first component at n is equivalent to P(n)∨S(n). The survivor classification gives the forward implication. An odd prime survives the sieve. A prime square m² also survives because its only nontrivial proper divisor is m. Here m≥21 and any prime m is odd. Its second component is equivalent to S(n)→P(n) pointwise. A second survivor unequal to m² is prime. Conversely every prime witness is unequal to m² and survives the sieve.

In [Y²,4Y²], S includes at most O(Y log²Y) inputs. There are O(Y) possible centers and O(log²Y) index pairs because the Fibonacci sequence grows exponentially. For every fixed α>0 this is o(Y·Y^α). Deleting S changes the cardinality of any set of distinct counted inputs by at most this lower-order term. When only o(Y·Y^α) incidences are nonunique, deleting S removes at most |S|+o(Y·Y^α) incidences as well. The resulting asymptotic therefore gives no pointwise conclusion on S.

## A finite list of alternatives cannot resolve even the smallest translate

Taking s=t=2 gives n=m²+2 for every prime m≥23. Fix any finite set of admissible alternate shift values h_i. The value h_i=2 gives the composite residual m². For each other value put Δ_i=h_i−2>0. Choose pairwise distinct odd primes q_i and nonzero roots a_i modulo q_i of a_i²≡Δ_i as follows. At each step choose M divisible by 2 and by all previously selected q_j. Choose an integer t large enough that Δ_i(tM)²−1>1, and take any prime divisor q_i of this integer. It divides none of Δ_i, t, M. Then a_i=Δ_i tM is nonzero modulo q_i and a_i²−Δ_i is divisible by q_i.

The Chinese remainder theorem gives a common residue a≡a_i modulo each q_i, coprime to their product. Dirichlet's theorem gives infinitely many primes m in that class. For sufficiently large such m every positive residual m²+2−h_i=m²−Δ_i exceeds its proper divisor q_i. Thus no fixed finite alternate-index or alternate-shift list can establish H2, including on this one translate. The unrestricted representation may use shifts growing with m.

Source of the registered conjecture and its reported finite verification is https://oeis.org/A154258. The project has not obtained a uniform pointwise proof for the growing family of shifts. The collision results cover the corresponding averages.
