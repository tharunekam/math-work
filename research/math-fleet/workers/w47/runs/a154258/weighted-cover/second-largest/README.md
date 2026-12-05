# Lower bounds on the second-largest prime factor of a covering step

Consider a positive step M and residue r whose progression lies in A154258. The verified local criterion implies that every admissible Fibonacci shift x = F_s + F_t² must agree with r modulo some prime divisor of M. The two parity tests use shifts of parity opposite to r, so 2 cannot provide this agreement. If M is odd the same argument applies, with either parity available. All shifts tested here use positive Fibonacci terms with at least one odd term, as required.

The earlier fleet checks require at least 25 distinct odd prime factors, with the largest at least 2203. The files here show that the second-largest must be at least 127. Under these three constraints the least possible odd radical is
**3325021188250727270081689030322814665055**, the product of the first 23 odd primes (3 through 89), 127, and 2203. This is a lower bound for a hypothetical step; existence at this bound is open.

## Large-prime collision census

There are 830 or 840 distinct admissible shifts up to 10¹³ on the two parities. The independently replayed collider census proves that every prime greater than 2000 covers at most 10 or 12 shifts, respectively. It supplies every residue class of cardinality at least five. Its proof uses a four-way pigeonhole partition and checked factorizations of every within-partition difference. See colliders/README.md.

## Exact finite obstruction

Suppose the second-largest factor is at most 113, and write Q for the largest. Grant one freely chosen residue for every odd prime at most 113, even when that prime does not divide M. As Q is greater than 2200, its chosen class either contains at most four surviving shifts, or is one of 238 (even) or 274 (odd) listed classes for Q>2200. Granting four arbitrary surviving shifts in the first case can only make covering easier.

The recursive search assigns one prime residue at a time. For a nonnegative row weight w, each remaining prime p contributes at most the largest weight in any one of its residue classes. The extra prime contributes at most the larger of the weight of the four heaviest rows and the maximum weight of any surviving exceptional class. If the sum of those bounds is less than the total weight, the branch cannot cover. At the pivot p, a residue that cannot supply the remaining deficit is infeasible. A residue covering zero rows is dominated by any residue covering a positive row. This justifies both pruning steps and does not depend on how the algorithm proposes new weights. Unsatisfiability of the relaxed calculation excludes every actual modular cover with this profile.

| Base bound | Relaxation | Even-input search | Odd-input search |
|---|---|---:|---:|
| 97 | any 10 / 12 omissions | 19,387 nodes | 17,486 nodes |
| 113 | four arbitrary omissions or one complete collider class | 315,004 nodes | 236,034 nodes |

For the base bound 97, a separate ascending-prime search visits every residue and outputs individual integer leaf inequalities. An independent Python verifier checks all 3,018 inequalities; its smallest strict margin is one. The complete trees and 22,527 adversarial cases are in validation/.

From the workspace root, run **bash research/second-largest/replay.sh** using Python 3, GNU factor, and a C++17 compiler. The two large-prime bounds in this note are finite necessary conditions for a covering progression. They do not decide the original universal question.
