# All primary divisors through 10^25 have a fresh successor above one million

Let N be either (13313^64+1)/2 or (39937^64+1)/2, and let R be the full fixed product in fresh-successors.md. For every prime q dividing N with q≤10^25, there is a prime s dividing q+1 with s>1,000,000 and s not dividing R.

Use E=R^4 times the product, over all primes ell≤1,000,000, of the largest ell-power ≤10^25+1. This is a 5,956,996-bit exponent built from 78,498 small prime powers. If q≤10^25 and every prime of q+1 either divides R or is ≤1,000,000, then q+1 divides E. The small powers cover the small primes. A prime s>1,000,000 cannot occur five times in q+1, since s^5>10^30, so the fourth power suffices for the remaining primes dividing R.

For every odd prime d≤379 put T=2(4+d)/(4−d) modulo N. All denominators are invertible. Its discriminant has square class d because T²−4=64d/(4−d)². The exact integer replay gives gcd(V_E(T)−2,N)=1 for all 74 discriminants in each layer, 148 checks total. If (d/q)=−1 for even one d, Frobenius interchanges the two inverse roots of x²−Tx+1 over the quadratic extension of F_q. The divisibility q+1|E would then give V_E(T)≡2 mod q, a contradiction.

Every q exceeds 12,582,913 by the previously checked direct-layer floor and is 1 mod 128 by the order-128 argument. Thus (d/q) is never zero, and by quadratic reciprocity (q/d)=(d/q). A hypothetical q with no fresh successor is a positive nonsquare 1 modulo 8 that is a quadratic residue at every odd prime through 379. Sorenson's published lower bound for the least such nonsquare is greater than 10^25, contradicting q≤10^25. See J. P. Sorenson, ANTS IX, “Sieving for pseudosquares and pseudocubes in parallel using doubly-focused enumeration and wheel datastructures”, table “New Pseudosquares”, https://antsmath.org/ANTSIX/slides/sorenson.pdf. The historical least-pseudosquare bound is an external finite computation. The 148 separate Lucas traces are included with their exact residues.

For unbounded q, the earlier Jacobi argument still guarantees at least one prime per layer with a fresh successor. This argument applies uniformly to every q throughout its stated finite range.
