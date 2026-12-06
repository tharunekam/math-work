# Congruences carried through a chain of selected prime scales

Let X be the independent Euler product with selection probabilities 1/p, m the product of selected primes through H, c/d=φ(m)/m reduced, and x∈(0,1) a point of bounded symmetric upper density of X. Fix C>0. W denotes either |X−x|≤C/H or |c/d−x|≤C/H. Fix ε>0 and 1/2<ρ<1. Call a selected prime p reachable if there is a strictly decreasing chain of selected primes from the formal initial bound H to p, each prime at least the ρ-th power of its predecessor. If H itself is a selected prime it can be counted as the first prime with equality at H.

Except on a subset of W of probability O(H^(−1−η)) for some η>0, simultaneously for every reachable p≥H^ε,

1. p divides d.
2. For any fixed δ>0, gcd(p−1,m/p)<H^δ and (p−1)/gcd(p−1,c)<H^δ.
3. For every other selected prime r, gcd(p−1,r−1)<H^δ.

Thus the entire product of reachable primes above H^ε divides the actual prefix denominator, including on the full-law window. The exponent ε can be arbitrarily small and fixed. Presence of a suitable chain is essential to this conclusion below the previous square-root range.

## Exact product of the inverse-interval estimates

Let k be fixed, Q₀=H, and put p_i∈[Q_i,2Q_i) in decreasing order. After removing all k primes let z be the residual prefix, keeping the actual tail in the full-law case. Reinsert the primes from smallest to largest. At step i prescribe any union of H^o(1) residue classes of moduli ≥M_i≥1, assigned as a function of z, the independent tail, and the already reinserted smaller primes. An unrestricted step uses M_i=1. Uniformly over the dyads in this range, the probability of the window, chain and all indicated restrictions satisfies

    H Pr(event) ≪ H^o(1) ∏_{i=1}^k [Q_(i−1)/Q_i² + 1/M_i].

Indeed, the unmarked residual product must lie within O(1/Q_k) of x because all removed factors shift it by O(1/Q_k). Its probability is O(1/Q_k). For the full law this is the upper-density hypothesis after dropping the conditions of nonselection; for the prefix, an independent tail after H decreases it by O(1/Q_k) with probability at least one half, by Markov and Σ_{p>H}p^(−2)≪1/H. Dropping the nonselection restrictions in both estimates enlarges a nonnegative sum.

Immediately after reinserting p_i, all still missing primes exceed the preceding scale Q_(i−1) up to fixed dyadic constants. Hence the product must lie within O(1/Q_(i−1)) of x. If the residual product before insertion is R, the interval of possible real primes is cut out by R(1−1/p); when nonempty R≥x/2, and its derivative shows that its length is O(Q_i²/Q_(i−1)). Each allowed class admits O(1+Q_i²/(Q_(i−1)M_i)) integer choices. The exact label-weight ratio for each insertion is 1/(p_i−1)≪1/Q_i. Multiplying these bounds, including the initial residual probability, gives the displayed formula by telescoping. This argument does not use a prime number theorem.

A shortest reachable chain above H^ε has bounded length depending only on ε and ρ. Otherwise an edge can skip an intermediate prime; at every two edges of a shortest chain the logarithmic exponent must drop by a factor less than ρ. Also Q_(i−1)/Q_i² ≪ H^{−ε(2−1/ρ)} up to fixed dyadic constants. Summing over the O((log H)^k) dyad choices permits any fixed H^δ modulus to produce a power saving. For example the exponents .65,.40,.24,.15 have consecutive inverse-interval savings .30,.15,.08,.06 and extend numerator and denominator control down to H^.15.

## Arithmetic consequences

Discard ω(m)>3 log(H)/log log(H) at cost H^(−3+o(1)) by the factorial-moment argument in high-mark-adaptive-congruences.md. For the final p, take 1 modulo each large divisor of the remaining label z. All removed larger primes exceed p−1, so none can divide it. The number of candidate divisors is H^o(1), yielding the first gcd estimate. For r initially outside the chain, choose instead each large divisor of r−1, using the divisor bound and the same count cutoff. For r larger than p in its chain, the same estimate uses the shorter chain ending at r, where p stays in the residual label.

Every selected r>p is itself reachable if p is reachable: insert it in its ordered position, preserving all power inequalities. If a reachable p≥H^ε had disappeared from the reduced denominator, some selected r>p would have p∣r−1. This contradicts the first gcd estimate for r with a threshold less than H^ε. Finally, for G=gcd(m,φ(m)) and a=p−1, the elementary valuation comparison a/gcd(a,c)∣gcd(a,G)∣gcd(a,m/p) proves numerator retention.

## Nonattained rational centers

If x=A/B is nonattained and W is the prefix window, then for any fixed reachable chain p₁>⋯>p_k≥H^ε, the same exceptional-set bound gives

    d ≫ p_k (∏_{i=1}^k p_i) H^(−kδ).

Delete these primes in descending order. At the ith step q=p_i still divides the reduced denominator, and all but H^δ of q−1 survives in the reduced numerator c'. This follows from the same gcd bounds after deletion, since the remaining label divides m. Write the current denominator qt. Nonattainment makes Bc'−A(q−1)t nonzero, since its vanishing would put the next Euler ratio exactly at x. It is divisible by gcd(c',q−1), and its magnitude is O(t): before deletion the ratio differs from x by O(1/p_(i−1)), with p₀=H. Consequently t≫q/H^δ. Also the current reduced denominator is q times the next denominator divided by gcd(q−1,next denominator), and the latter gcd is <H^δ. Combining this recurrence through the penultimate mark with the final t bound gives the asserted product.

The accompanying verifier tests 22,065 numerator retention divisibilities, 16,945 exact denominator deletion identities, 4,943 nonzero rational divisibility instances at 3/4, and 960 telescoping weight formulas. The density assumption follows from any finite ordinary derivative. The theorem supplies necessary conditions on bridged sectors; the unbridged low-prime mass and the full prize theorem remain open.
