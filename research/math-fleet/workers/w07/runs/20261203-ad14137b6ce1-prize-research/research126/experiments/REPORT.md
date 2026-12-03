# Bounded and unrestricted-height experiments for Erdős problem 126

## Periodic columns

Let q be fixed. For each residue r in R choose a positive width w_r. At scale X take the positive integers a congruent to r with a at most X w_r. The size of this set is asymptotic to X sum(w_r)/q. For each reduced prime class u mod q, write k(u,i,j) for the unique integer in [1,q] satisfying ku=i+j modulo q. The normalized prime-support coefficient, measured relative to 2n/log n, is

    C = q sum_u max_{i,j in R} (w_i+w_j)/k(u,i,j) / (2 phi(q) sum_i w_i).

Indeed, for fixed i,j the two columns realize, by distinct summands, every permitted integer sum in an interval between O(q) and (w_i+w_j)X−O(q). This includes different representatives from the same column when i=j. A prime p in class u can divide such a sum up to the leading cutoff (w_i+w_j)X/k(u,i,j). The prime number theorem in each fixed reduced residue class proves the formula. Divisors of q do not affect the leading term.

The same expression is a lower bound when individual columns are any fixed finite unions of positive real intervals dilated by X and restricted to their residue class. At each u and pair i,j the available scaled primes include the interval sumset (E_i+E_j)/k(u,i,j), apart from endpoint errors of size O_q(1/X). Its Lebesgue measure is at least (|E_i|+|E_j|)/k(u,i,j) by the one-dimensional Brunn–Minkowski inequality. Left-justified intervals attain all these bounds together. This statement concerns fixed macroscopic patterns, so it does not assert uniformity over growing q or varying interval patterns.

For equal heights, periodic.py exhausts all subsets of Z/q for 2 ≤ q ≤ 19. It compresses repeated sumsets, retaining the largest progenitor for each sumset. exhaustive-periods.txt records a numerical comparison followed by exact evaluation of the minimizing witness. The more general certificate below verifies exact lower bounds.

For arbitrary unequal heights, unequal.py sets sum_i w_i=1 and introduces upper bounds z_u satisfying

    w_i + w_j <= k(u,i,j) z_u.

For fixed R the objective is sum z_u. A precise lower certificate at value C=1 is a collection of nonnegative rational prices y_{u,i,j} for unordered pairs, with repeated endpoints counted twice, satisfying

    sum_{i,j} k(u,i,j) y_{u,i,j} <= 1 for each u,
    sum over incident y >= 2 phi(q)/q for each i.

Multiplying the inequalities by these prices proves the lower bound for every nonnegative width vector. The code uses SciPy HiGHS to propose such prices, recovers rational values with bounded denominators, rescales by max(1,max row cost), and checks both conditions using Python's Fraction. Prices are recomputed on each run. The certificates do not rely on an assumption about numerical precision. One support per symmetry orbit suffices: multiplication by a unit permutes columns and prime classes, and translation by q/2 for even q preserves all residue sums. The singleton zero residue attains C=1 for every q.

| q | Nonempty residue subsets | Support orbits with exact dual checks |
| --- | ---: | ---: |
| 6 | 63 | 23 |
| 10 | 1,023 | 149 |
| 12 | 4,095 | 719 |
| 14 | 16,383 | 1,423 |
| 15 | 32,767 | 4,343 |
| 18 | 262,143 | 22,207 |
| Total | 316,474 | 28,864 |

Run with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python unequal.py 6 10 12 14 15 18. unequal-certified.txt is the execution receipt. The equal-height simulated-annealing search in mixed.cpp checked 192 cardinality/modulus settings between q=30 and q=330. It excluded symmetric patterns, simple dilations and pullbacks when recording a candidate. The lowest recorded value, exactly 495/328, came from deleting one residue from the pullback {0,1,2} modulo 6 in Z/330. The recorded values are heuristic upper bounds on their corresponding search minima. To replicate, compile with g++ -std=c++17 -O2 mixed.cpp and run the executable with 30 42 60 70 84 90 105 120 126 150 180 210 330. mixed-results.txt lists witnesses. The separate polynomial-height theorem from the construction investigation excludes approaching C=0 in this family.

## Rational S-unit anchors

unit_cliques.py enumerates primitive triples of S-smooth positive integers a+b=c up to a specified c cutoff by assigning disjoint prime supports to the three coprime terms. Direct small-cutoff checks against all coprime pairs agreed for S={2,3,5}, {2,5,7,11}, and {2,3,5,7,13} at c≤1000. For fixed rational t≥0 with 2t+1 an S-unit and anchors t,t+1, every additional nonnegative vertex x satisfies h=x+t and 1+h both S-units, hence h=a/b or b/a for such a triple. The graph is formed by exact divisibility of rational sums and solved by a coloring-bounded clique search. Each displayed witness was checked for every pair. Only runs marked finished=true certify optimality inside the enumerated graph.

When t=0 the result applies to all rational cliques with S-unit positive vertices, as scaling by a positive member adds the anchor 1. Adding the vertex zero is always possible. This is also exactly the integer subcase 0 in A after scaling away denominators supported on S. The complete S-unit equation counts in R. von Känel and B. Matschke, Data for elliptic curves and classical diophantine equations, Table 1 (https://bmatschke.github.io/solving-classical-diophantine-equations/), turn our bounded ABC enumerations into complete lists for the first 5 and first 6 primes.

| S | ABC triples | Largest c found | Nonnegative maximum with 0 | Positive maximum when all ratios are S-units |
| --- | ---: | ---: | ---: | ---: |
| 2,3,5,7,11 | 190 | 18,225 | 9 | 8 |
| 2,3,5,7,11,13 | 545 | 1,771,561 | 11 | 10 |

The positive maximum concerns a common S-unit normalization; the original prime support may otherwise include a prime from a shared scale. For the second row, one integer witness including 0 is {0,6,10,15,30,50,60,90,150,210,390}. The primitive height is 66. Without the externally established counts, the searches certify only their stated finite cutoff. The alternative set {2,3,5,7,17} was independently searched with cutoff 10^30, but no external completeness claim is made for it.

Reproduce with python unit_cliques.py 30 2,3,5,7,11, python unit_cliques.py 24 2,3,5,7,11,13, and python unit_cliques.py 30 2,3,5,7,17. The corresponding unit-*.txt files contain the full run receipts. The anchored graphs allow enormous inputs and were not bounded by the previous small search window for integers.

No experiment or finite certificate here proves the asymptotic little-o claim.

## Height profiles and non-unit anchor gaps

height_profile.py conditions on a specific pair 1,x after scaling by a positive S-unit vertex. Its primitive sum height is numerator(x)+denominator(x). For each reciprocal class x>1, the program solves the full induced graph on its neighbors and adds x. Every positive clique with at least two members can be scaled in this way, so this captures the maximum over all primitive pair heights above a threshold. The prime supports through 13 and through 17 yielded exactly 545 and 1,433 ABC triples, matching the complete published solution counts. Every coloring search in heights-six.txt and heights-seven.txt terminated exhaustively. The counts include an added zero vertex.

| Minimum primitive height | Maximum size for primes ≤13 | Maximum size for primes ≤17 |
| ---: | ---: | ---: |
| 2 | 11 | 12 |
| 100 | 10 | 12 |
| 1,000 | 7 | 9 |
| 10,000 | 6 | 7 |
| 100,000 | 3 | 5 |
| 1,000,000 | 3 | 4 |
| 10,000,000 | 0 | 3 |

The value 0 indicates that no qualifying pair exists. S-unit ratios are an essential condition here. Commands are python -B height_profile.py 18 2,3,5,7,11,13 and python -B height_profile.py 12 2,3,5,7,11,13,17.

mixed_anchors.py separately treats rational vertices of unrestricted numerator support and all heights for the first five primes S when the two anchors are fixed. Write the two anchors as t,t+D with D a positive integer supported only on 13 and 17, after rational S-unit scaling. Any other vertex x has h=x+t and h+D both S-units. To generate the complete H_D, take primitive triples u+v=w for the first seven primes in which u,w are S-units and the part of v outside S equals D. Then h=Du/v and h+D=Dw/v. Conversely, clearing the denominators of h,h+D and reducing their ratio to lowest terms gives such a triple. For each candidate anchor sum s=2t+D tested, the remaining graph was exhaustively solved by coloring and each witness verified at every pair.

The collection of anchor sums sampled was finite. We took all h+D, h in H_D, and all powers of any single p in S in the feasible interval D ≤ s ≤ D+2 max(H_D). It does not exhaust all possible anchor sums.

| D | Size of complete H_D | Number of anchor sums tested | Largest clique found |
| ---: | ---: | ---: | ---: |
| 13 | 158 | 190 | 9 |
| 17 | 140 | 165 | 9 |
| 169 | 49 | 67 | 6 |
| 221 | 39 | 51 | 6 |
| 289 | 30 | 37 | 5 |
| 2,197 | 14 | 38 | 4 |
| 2,873 | 12 | 21 | 4 |
| 3,757 | 9 | 26 | 4 |
| 4,913 | 7 | 15 | 3 |

An integer example with mixed prime factors in the elements is {1,41,449,8191,8959}. Its primitive height is 17,150 and all ten pair sums have prime support in {2,3,5,7}. The high-height examples found have too few members to suggest an asymptotic construction. The command python -B mixed_anchors.py reproduces mixed-anchors.txt.
