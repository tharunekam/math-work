# Binary-anchor complement bound for the level-18 forest

Research theorem, not a Lean-checked or registered proof. This strengthens the earlier descendant-forest valuation deficit **conditionally on 3 dividing the binary exponent**. It is independent of enlarging the finite descendant closure cutoff.

Use the hypotheses and notation of [the descendant-forest packet](../descendant-forest/README.md): n unitary perfect, 53 its only repeated odd prime, a = v2(n) = 2 mod 4, e = v53(n), and m = 262144 or 786432 with e an odd multiple of m. The seed roots Q are the distinct prime divisors of F=(53^m+1)/2; T is their full ordinary descendant forest, with 53 removed from the ordinary edges. Write B=sum_T v2(p+1), V=sum_T v53(p+1), D=m-V, and E_T=product_T (p+1)/p. The earlier cancellation identity gives D>=1 and

    2^(B+1)/53^D = (1+53^(-m)) E_T > 1.

Assume additionally 3 | a. Then a=6 mod 12; 5 and 13 divide 2^a+1 (2^2=-1 mod 5 and 2^6=-1 mod 13). Both are ordinary primes of n. Their components force 3 and 7, respectively, since 5+1=6 and 13+1=14. Each of 3,5,7,13 is distinct, ordinary, and outside T. Indeed 5 and 13 have the binary component as unique supplier; 3 and 7 have 5 and 13 as unique suppliers. The seed primes have their supplier in the 53 component, and every other vertex of T has an ordinary supplier inside T. Uniqueness follows by taking the ordinary prime valuation in the original unitary product identity. Equivalently, induction down the two short binary paths shows none can occur in T.

Let E_all be the Euler product over all ordinary odd primes of n. Dividing the unitary identity by n gives exactly

    2 = (1+2^(-a))(1+53^(-e)) E_all.

The four fixed outside factors give E_all >= E_T * (4/3)*(6/5)*(8/7)*(14/13) = E_T * 128/65. Therefore E_T < 65/64. In particular

    1 < 2^(B+1)/53^D < (65/64)(1+53^(-m))
      <= (65/64)(1+53^(-10)).

When e=m the stronger strict upper bound 65/64 follows by canceling the matching 53 factor directly. No such cancellation is assumed for larger e.

For each D, the smallest power of two strictly greater than 53^D is the best candidate for this interval. All D from 1 through 113 fail, by integer cross multiplication (see verify.py). The replay cross-checks each decision by independently constructing the largest power of two below the integer floor of the upper endpoint. At D=114 the relaxed interval admits B=652; this does not assert realizability or compatibility with the rest of the forest conditions.

Consequently V <= m-114, and the contribution outside the entire seed forest is >= e-m+114, conditional on 3 | a, in both pure and triple cases. The contrapositive says that any admissible D below 114 forces 3 not dividing a. The argument does not prove an outside-contribution upper bound or root finiteness. It uses the four mandatory small binary descendants, not a stronger prime progression bound. For 3 not dividing a the previously established forest deficit remains unchanged by this packet.

The original binary factor forcing is consistent with the ledger's 65|n result in the triple-exponent binary branch. The predecessor forest theorem, four anchor divisibility checks, and the new exact numerical interval are separate obligations for formalization. No new Lean compilation or axiom audit is claimed.
