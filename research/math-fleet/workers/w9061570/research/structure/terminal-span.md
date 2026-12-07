# Greatest-prime exponent versus the number of prime divisors

If a nontrivial fixed point has r distinct prime divisors and its greatest prime q has exponent b, then b < r. For r≤4 use the terminal classification in arity-two-three.md and arity-four.md, together with the already established exclusion of a single prime power. The following proof treats arbitrary r≥5 without a prime cutoff assumption.

For a leading block p^a, (pD(a)+a+1)/p^a ≤ (10p+2)/p ≤ 11, since D(a)≤10a, a+1≤2a, and a≤p^(a−1). For any subsequent block its width to product ratio D(p)D(a)/p^a is at most 10D(p)/p and hence at most 100. The code-prefix bound therefore gives q^b < 11·100^(r−2)D(q)D(b), and hence q^(b−1)/b < 11·100^(r−1). The function q^(j−1)/j is nondecreasing on positive integers, so b≥r requires q^(r−1)<11r·100^(r−1).

If r≥31, q≥127 (the 31st prime). The opposite inequality holds at r=31 by the integer check 127^30≥341·100^30, and propagates since 127r≥100(r+1). If 5≤r≤30 and q≥273, start instead from 273^4≥55·100^4 and apply the same induction. Only 5≤r≤30 and q≤272 remain. The full positive-exponent product inequality gives 2^(a−1)/a < 11·100^(r−1) for each exponent a. At a=8r, the opposite inequality holds: it holds at r=1 and multiplying the left numerator by 256 dominates the change of at most 2·100 on the right. Consequently all exponents in the finite check lie below 8r.

For the first search, select the smallest prime p, the terminal prime q and power b, and the cardinality r. The terminal decimal digit determines whether 2 or 5 is present. Among remaining primes smaller than q enforce any mandatory 5, then select the largest remaining gains 10D(z)/z to calculate an exact rational upper bound for possible prefixes. Only 323 positive starting intervals survive. Each individual loss from a higher exponent must be smaller than the integer ceiling of this slack. The forward enumeration visits possible prime powers in increasing order, uses the exact decimal-prefix bound at every node, and tests literal full equality at the leaves. It inspected 121,210 nodes and compared 52,893 completed codes. There were no fixed points.

The independent reverse proof enumerates the selected factors from q downward. Each suffix retains three separate integers: its product, its width, and its literal code. At each stage 11 times the maximal available interior gains bounds all possible earlier prime powers. It treats the exact leading block only at the final step and does not reuse the table of 323 starts. Across 198 outer cases its 84,294 recursive nodes give 54,205 exact integer comparisons, again with no equality. Neither enumeration relies on the separate lower bound that a fixed point needs a prime at least 61.

Run `node terminal_span.mjs` in this directory. Both checks use exact integer arithmetic for every decisive inequality. The recorded decimal slack only bounds individual exponents after it has been rounded upward to a strictly larger integer. The new result is an ordinary universal necessary condition on fixed points.

## Number of repeated primes at growing arity

Let k count the distinct repeated prime factors. The same product inequality gives the explicit bound (k+1)! < 2^k·11·100^(r−1). In fact, if the repeated primes are listed as t₁<⋯<tₖ, then tⱼ≥j+1 and tⱼ^(aⱼ−1)/aⱼ≥tⱼ/2. All omitted factors are at least one.

A weighted version controls excess multiplicity above any real Y>2. Since a≤2^(a−1), each factor p^(a−1)/a is at least (p/2)^(a−1). Multiplying the factors with p≥Y gives

    Σ_{p≥Y} (a_p−1) < log(11·100^(r−1)) / log(Y/2).

There are at most Y distinct primes smaller than Y. Setting Y=r/(log r)^2 consequently gives limsup k·log(r)/r ≤ log(100) along any sequence of fixed points with r→∞. In particular the fraction of distinct primes occurring to exponent one tends to one. This conclusion permits the sequence to have bounded or unbounded excess multiplicity at its small primes.

## The neighboring exponent

If a fixed point has at least three distinct prime divisors, the stronger bound b≤r−2 holds. The terminal exponent is already one at arities three and four. For r≥5 the previous theorem excludes b≥r, so only b=r−1 remains. The gain inequality would require q^(r−2)<11(r−1)100^(r−1). At r=40 the fortieth prime is 173, and 173^38≥11·39·100^39. As r increases the inequality in the opposite direction propagates because 173(r−1)≥100r. For r≥5 and q≥1641 the same argument starts at 1641^3≥44·100^4. Thus 5≤r≤39 and q≤1640 cover all exceptions.

The forward enumeration over this extra diagonal gives 1,876 feasible starts, 32,997,920 internal visits and 20,176,149 complete integer comparisons with zero equalities. The independent backward traversal gives 465 possible outer cases, 28,320,832 nodes and 20,766,001 fully tested decimal codes. It again returns zero fixed points. An arity-three result is available in canonical R2.H2. Its reuse here does not establish any new proof submission for that step.

Run `node terminal_span.mjs --gap-two` to replay this diagonal. The default invocation retains the original rank bound.
