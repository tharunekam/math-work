# Core 12: arbitrary repeated support powers at degree two

W39 generation 44. Extends the generation43 core-12 theorem at 66b837eafc023e2b97502ea2d5b02b921ce418b9. The main new step is to reallocate the allowed hit at q=5 to the joint q=5,25 family if necessary, rather than treating the additional prime-power group as another independent charged coordinate.

## Theorem

Let M be a positive even modulus and R a residue. For each odd prime p dividing M with R nonzero modulo p assume its exact Fibonacci matrix period P_p divides 12q and q divides P_p, with q a positive integer coprime to 6. Vertices are distinct nontrivial exact extra parts q. Two vertices are adjacent if gcd(q,q')>1. If the graph has maximum degree two, the progression R mod M contains infinitely many positive integers with a registered odd-prime + positive Fibonacci + Catalan representation.

There is no bound on individual prime-power exponents, support sizes, number of vertices, modulus prime powers or periods at zero-residue coordinates. Multiple exponent vectors of the same support are separate adjacent vertices, not compressed into one vertex.

## 1. Repeated-power capacity bounds

For the uniform independent prime-power unit space (see generation44-degree-four-powers), the one-hit argument for core 12 is unchanged: the full 2-part divides 4, so the even-index collision obstruction excludes any two distinct hits. For p=5 the Jordan calculation applies only to q=5. For other primes p the bound p=+/-1 mod 2q and primitive quotient J=product_(e|q) F_(6e)^mu(q/e)<2 alpha^(6 phi(q)) still apply. The quotient is integral by the homogeneous cyclotomic identity of generation42 and its extension to even cores, which allows all odd q, not just squarefree q.

For every prime power l^a with l>=5 the inequality phi(l^a)>=l^(6a/7) follows from (l-1)^7>=l^6, so phi(q)>=q^(6/7) also for repeated powers. The previous q>=3000 argument gives h/phi(q)<1/4 verbatim. For q<3000 that is not squarefree, the two independent programs calculate the exact quotient via fast doubling and recursive prime-power enumeration versus linear Fibonacci recurrence and integer SPF factorization. As before all eligible factors p<=2^20 with p=+/-1 mod 2q are removed with full valuation, and the bit length of the remaining integer bounds the number of larger eligible prime factors. There are 89 such q, only q=25 with h/phi(q)>=1/4, with upper bound h=6, phi(q)=20. It need not be factored further for this proof.

The earlier complete squarefree capacity census is inherited, not rerun: for prime q=5,7 use h<=4; for other prime q the bad probability for any hit is strictly less than 1/2; for composite squarefree q it is <=1/4, with equality possible only at q=35. The additional repeated-power cases other than 25 all have strict quarter bounds.

## 2. Charge at most one hit across q=5 and q=25

Write H_q for the number of nonzero-residue prime coordinates hit by the Fibonacci choice in a q group. The one-hit lemma gives E[H_q]<=h/phi(q). Uniform marginal distributions hold even when the q groups overlap in a prime-power variable.

If q=25 occurs and q=5 does not, charge q=25 with the bad event H_25>=2; its probability is at most (6/20)/2=3/20. It then has the same singleton-support graph behavior as q=5, but with a strictly smaller bound than 1/2. If q=5 occurs without q=25, use the old H_5>=2 event with probability <=1/2. If neither occurs, there is no charge at 5.

If both occur, their support sets equal {5}. They are adjacent and have identical neighbor sets apart from each other. Under degree two, their component is therefore either an isolated edge or a triangle with exactly one other vertex q' divisible by 5. In the triangle every vertex already has degree two. Such q' is composite and distinct from 25; its any-hit event has probability <=1/4. Replace the two events at 5 and 25 by the joint event H_5+H_25>=2. Markov's inequality gives probability at most (4/4+6/20)/2=13/20; no independence is assumed. Even in the triangle the union bound with the remaining q' event is at most 13/20+1/4=9/10<1. Hence the entire isolated component has a choice with at most one hit across 5 and 25 and no other hit. Its variables are disjoint from all other components. The q=7 charge cannot occur in this component because its support is disjoint from {5} and the triangle cannot have additional neighbors.

## 3. Remaining degree-two components

In the remaining graph define the exceptional singleton-support events to be the prime-q groups and, if 5 is absent and 25 present, the charged 25 group. These distinguished vertices have distinct single-prime supports. Charge q=7 by H_7>=2, with probability <=1/3, and charge 5 or 25 as above. For every other distinguished singleton use the any-hit event; its probability is <1/2. Only q=5 can have bound 1/2. All nondistinguished vertices (including higher prime powers) have any-hit probabilities <=1/4, strictly below except possibly q=35.

A distinguished vertex of degree two lies in a triangle because both neighbors share its singleton prime. In a path they are endpoints, and in cycles of length >=4 there are none. The path/cycle induction from generation43 applies with no change: start a path at an endpoint with probability <1/2, maintain interior conditional probability <1/2 via the quarter bound and joint nonneighbor independence, and the final endpoint has conditional probability <1. For a long cycle the two conditional endpoint absence factors after removing the closing vertex are >1/2, so their product >1/4. For a triangle there is at most one distinguished singleton, since their prime supports are distinct; if its probability is <1/2 the union bound is strict, and if it is q=5, at most one of the other two vertices can have the exact-quarter upper bound q=35. The total is still <1. A triangle without a distinguished singleton has union bound <=3/4. Isolated vertices have positive avoidance probability. This proves joint avoidance of every remaining bad event.

As a result at most two total nonzero-residue hits remain: one at the 5/25 family and one at 7. The prime-power variables are independent across components and the choice extends to the lcm of all relevant pair periods by unit-reduction surjectivity.

## 4. Transfer and limitations

The previous zero-rank and parity argument for s=m*u, m=6 or 2, applies unchanged, with F_6=8 and F_2=1. The inherited reviewed two-odd-prime Catalan support construction makes the residual coprime to the modulus while preserving odd parity. Dirichlet's theorem supplies infinitely many positive primes in the resulting class.

The new power-family charge argument is genuinely different from assuming every composite q has a quarter bound: q=25 exceeds that bound in the capacity census. The component-level reallocation avoids needing an additional third charged coordinate. This remains a restricted progression theorem, not a full proof or counterexample. The two exact arithmetic replays check the finite inputs, not the symbolic proof in Lean. There has been no separately tasked independent analytical review of this packet.
