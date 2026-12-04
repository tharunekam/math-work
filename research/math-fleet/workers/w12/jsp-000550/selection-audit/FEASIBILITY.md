# JSP-000234 feasibility audit, 4 December 2026

**Decision.** Keep the current JSP-000550 claim. The covering-system problem has an exact finite certificate for a positive answer. Both the prior exclusions and the additional calculations below make an immediate search a poor bet. No residue assignment, full search, external claim or submission was initiated.

## Target and prior work

Choose a finite set of distinct primes $p\ge5$, with one residue $r_p$ modulo $p-1$ for each chosen prime, whose congruence classes cover every integer. A positive solution would supply both the prime list and the residues. The pinned Formal Conjectures target requests a finite index type, proper nonzero ideals, injective moduli, and union equal to the whole integer ring. The separate $p\ge3$ theorem permits Selfridge's modulus 2. [Catalog](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0201-0300.md#JSP-000234) · [Exact Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/273.lean) · [Structure definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean)

Five historical awards PRs appeared in the exact-ID search. PRs 281 and 299 use 3. PR 5098 explicitly records this limitation. PR 2616 shows the moduli 2 and 4 alone cannot cover. PR 3487 names Erdős 234, a different problem from Erdős 273. The open exact-ID result and three fleet issue searches were empty at the recorded time. None of those results reserves a target. [Exact search receipt](PRIORITY_RECEIPT.json)

The cited research note uses Theorems 3.1–3.2 of Balister, Bollobás, Morris, Sahasrabudhe and Tiba (BBMST). Its rational calculation gives an upper bound below 1 for the 149 allowable moduli with prime at most 877. The authors also exclude direct periods 55,440, 110,880, 166,320 and 720,720. Its flat SAT solver had timed out on several of those impossible instances. [Published note](https://github.com/idealombrer/erdos-273-covering-pm1/blob/9d81d4ba5dea78fa66a2fb8ae21212fe5a8a7760/PAPER_273.tex) · [Published period certificates](https://github.com/idealombrer/erdos-273-covering-pm1/blob/9d81d4ba5dea78fa66a2fb8ae21212fe5a8a7760/certificates/unsat_lemmas_sieve.out) · [BBMST, pages 7–8](https://arxiv.org/pdf/1811.03547)

## A stronger necessary condition

**Every qualifying cover must use a prime greater than 2,003.** The following argument combines an elementary deletion rule with BBMST's published theorem and replayable exact rational arithmetic. It does not determine existence. The check is in Python. No claim of first discovery or Lean verification of this bound is made here.

Let $D$ be the currently available moduli and $M=\operatorname{lcm}(D)$. If $q^a\parallel M$ and fewer than $q$ members of $D$ are divisible by $q^a$, discard all such members. Indeed, project from integers modulo $M$ to integers modulo $M/q$. Each discarded congruence hits at most one of the $q$ lifts of any point, whereas a surviving congruence hits every lift or none. If the assigned subset of $D$ covered, the assigned surviving subset would therefore still cover every fibre. The proof applies to every residue assignment and to every subset of $D$. Repeat on the smaller pool.

Starting with every prime from 5 to 2,003 gives 302 moduli. The receipt lists 82 valid deletions reducing the pool to 84 moduli. For that core choose distortion parameters $3/20,0,2/5,19/40,19/40,1/2$ at the primes $2,3,5,7,11,13$, respectively. Using BBMST's formula gives

$$
\eta_{\rm upper}=\frac{786254731370681}{791206923386880}<1 .
$$

For clarity on the arithmetic, write each $d=u q^j$ by its largest prime $q$, and put $w(u)=\prod_{r\mid u,\ r\ \mathrm{prime}}(1-\delta_r)^{-1}$. The first-moment upper bound at $q$ is the sum of $w(u)/d$. The second sums $w(\operatorname{lcm}(u,v))/(q^{i+j}\operatorname{lcm}(u,v))$ over ordered pairs $u q^i,v q^j$ at that prime. Sum the minimum of the first bound and the second bound divided by $4\delta_q(1-\delta_q)$, using the first bound when $\delta_q=0$. BBMST guarantees an uncovered integer if this sum is below 1. Both displayed moment bounds are monotone in the available moduli, so the same conclusion holds for every subpool. [Exact certificate](RANGE_2003.json) · [Verifier](verify_profiles.py) · [Replay output](REPLAY.txt)

## Smooth-period feasibility

For each period $L$, the whole relevant pool is $D_L=\{d:d\mid L,\ d\ge4,\ d+1\text{ prime}\}$. Choosing all available moduli is harmless for a decision procedure because an existing cover can be extended by assigning arbitrary residues. All ten pools below were subjected to the same exact checks. No prime-digit deletions occurred in these ten pools. The decimal columns below are display approximations of exact fractions.

| Direct period | Available moduli | Direct upper bound | Result |
|---:|---:|---:|---|
| 55,440 | 43 | 0.834077 | Excluded |
| 110,880 | 52 | 0.858742 | Excluded |
| 166,320 | 58 | 0.875983 | Excluded |
| 720,720 | 79 | 0.872622 | Excluded |
| 1,441,440 | 96 | 0.900998 | Excluded |
| 24,504,480 | 177 | 0.927860 | Excluded |
| 73,513,440 | 243 | 0.977619 | Excluded |
| 232,792,560 | 250 | 0.912720 | Excluded |
| 26,771,144,400 | 658 | 0.999401 | Excluded |
| 321,253,732,800 | 1,283 | 1.096463 | Undecided |

Periods need not form a divisibility chain. A nonexcluded pool may be impossible. The largest sample would use 377,719,067,584 Boolean residue selectors in the straightforward one-hot formulation. Testing these ten periods gives no global estimate of the smallest possible period. [Full rational certificates](PERIODS.json)

## Sparse search design if future evidence changes the decision

1. Select a period $L=2M$ with known prime factorization. Form $D_L$, apply the deletion rule, the direct moment sieve, and the two-cover test below. Skip exclusions before creating any residue variables.
2. Write $d=2h$. Each $d$ chooses exactly one parity $e\in\{0,1\}$ and one residue $s\pmod h$. In that half $n=2t+e$ is covered precisely when $t\equiv s\pmod h$. Both halves of $\mathbb Z/M\mathbb Z$ must be covered. Their modulus sets are disjoint. Impose the necessary budget $\sum_{h\text{ assigned to }e}1/h\ge1$ in each half. Exchange the halves to fix the location of a distinguished modulus. Each half can independently translate its residues, allowing one distinguished residue in each known half to be zero. The half-moduli 2 and 3 can be assigned to different halves. One cannot impose a universal rule that one of the halves lacks both.
3. A further allocation-independent sieve follows from the same BBMST bounds. With a single fixed $\delta$, the explicit upper bound $E(S)$ on the sum of moment minima is superadditive for disjoint modulus sets: the first-moment expression adds, the second gains nonnegative cross terms, and taking the minimum preserves this inequality. If $H=\{d/2:d\in D_L\}$ can be split into two covers, $E(H)\ge E(H_0)+E(H_1)\ge2$. A rational upper value below 2 excludes the period. For the undecided sample the recorded half-pool bound is about 2.19293. Both tests remain inconclusive there.
4. A sparse master problem has a parity bit per $h$ and one prime-power digit variable per digit of its selected residue. A concrete uncovered input $(e,t)$ gives one disjunctive constraint: at least one modulus must be assigned to $e$ with residue equal to $t\bmod h$. Use Tseitin variables for prefix equalities on the CRT coordinates and add examples incrementally. Every valid cover satisfies every added clause.
5. To check a tentative assignment, choose free CRT digits for $t\pmod M$ in one half. For each assigned modulus add the clause that at least one of its specified digits differs. A model gives an actual uncovered integer by CRT. If the verifier proves unsatisfiability for both halves, the assignment covers all of $\mathbb Z$. Checking a tentative assignment by sampling can only refute it. At a fixed period the master/oracle loop terminates in principle because each counterexample eliminates the current assignment, but the finite bound on iterations is too large to support a practical completion estimate.
6. Export a positive witness as the prime/residue list plus an independently checkable coverage certificate. One option is a CRT digit decision tree in each half. Every branch of a node must be present and each leaf must include the index of a covering modulus whose digits have already been fixed to the right values. A Lean proof can recursively validate the trees, lift to $\mathbb Z$, and construct the requested `StrictCoveringSystem`. If the tree is too large, a checked unsatisfiability certificate for the exact two complement formulas is an alternative. Either representation has to be produced and verified before concluding existence.

The sparse formulation removes the linear storage cost in $L$ for the initial model. It does not address the combinatorial difficulty of finding the two simultaneous covers. The prior author's flat, nested and greedy experiments provide no starting assignment near a certified complete cover at the surviving period. A feasibility score of 1.096463 by itself gives no reason to launch a search.

## Reproduction

In this directory, `python verify_profiles.py` replays every recorded assertion with Python's standard library, using direct ordered-pair rational sums and trial division. The optional discovery program `profile_periods.py` uses NumPy to choose distortion parameters and SymPy to construct its input pools. Its final verdicts use rational arithmetic. It can regenerate the tables with `OPENBLAS_NUM_THREADS=1 python profile_periods.py` and the range certificate with the additional argument `--range-2003`. The stored rational parameters and the independent verifier determine the exclusions without any floating-point optimization.
