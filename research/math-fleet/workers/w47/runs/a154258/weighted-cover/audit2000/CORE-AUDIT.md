# Independent audit of the modular exclusion through 2000

At W47 checkpoint `24f0c88f0e973b627d3edf2c2f4679fbe2c69017` the recorded exclusion holds for both input parities. The eight source, data and output blobs in `source-bindings.json` match the pinned worker branch. The audit independently checks integer witnesses for every node of each core noncover tree, replays every group in the lifting certificate, and verifies the step-bound arithmetic. The prior result requiring 25 distinct odd primes is an input to the last calculation.

## Core search

The input rows are actual index pairs $(s,t)$. The verifier uses Fibonacci fast doubling on the indices themselves, first modulo 2 and then modulo each of the 51 primes. It checks $s,t\ge2$, at least one odd Fibonacci value, and $\left(1+F_s+F_t^2\right)\bmod 2$ equal to the claimed input parity. Restricting a search to a finite subset of valid pairs suffices here. An assignment covering every eligible pair would cover the subset. The verification therefore does not assume the random sampler is exhaustive or the extra even-input sampling filter is an equivalence.

At a node let $S$ be the remaining rows, $P$ the remaining primes and $w(x)$ the supplied positive integer row weights. Write $W=\sum_{x\in S}w(x)$, and let $c_p(r)$ be the weight of the rows hit by residue $r$ at $p$. Put $C_p=\max_r c_p(r)$. Any full cover must have $\sum_{p\in P}C_p\ge W$, since summing the covered weights counts every row at least once, possibly more. A strict deficit proves a leaf. This remains sound with repeated index pairs.

For a pivot $p$, a proposed class can be discarded when $c_p(r)+\sum_{j\ne p}C_j<W$. Equality must retain the branch. A choice hitting zero rows cannot succeed unless a choice hitting a nonempty class also succeeds, because replacing an empty class by a nonempty one can only add covered rows. There is a nonempty class whenever $S$ is nonempty. A retained child deletes exactly the rows hit at the pivot. Induction on remaining primes establishes the tree proof.

The witness emitter inserts writes into the original C++ source without changing its decisions. The checker independently recomputes every residue, weight histogram, omitted-class inequality, retained child and leaf deficit. It checks that every required positive-hit branch appears exactly once, that each listed branch is required, and that the full trace is consumed. It uses the JSON core prime list. The producer reads the separate text prime list. Node weights are arbitrary proof inputs to the verifier, which contains no producer reweighting, pivot-selection algorithm, generator seed or Pisano table.

| Input parity | Pairs | Branch nodes | Strict capacity leaves | Smallest leaf deficit | Positive-hit classes dropped by threshold |
| --- | ---: | ---: | ---: | ---: | ---: |
| Even | 32,768 | 25 | 105 | 206 | 20 |
| Odd | 32,768 | 23 | 105 | 16 | 0 |

The largest verified single-row weights were 4,224 and 3,351 respectively. Consequently the signed 64-bit capacity arithmetic and 16-bit unsigned witness serialization are ample. The C++ square calculation is also in range for every recorded prime. The replay binds its two regenerated proof trees by their SHA-256 digests in `core-0.json` and `core-1.json`.

## Adversarial cases

The first two-column example has seven rows. Four copies of $(0,0)$ occur alongside $(1,1),(1,2),(1,3)$. The unique cover chooses the three-hit class 1 at the first prime and class 0 at the second. Three is exactly the threshold. The four-hit first class fails. Changing one of the four copies to $(0,2)$ destroys every cover. A separate instance with five copies of $(0,0)$ and three distinct diagonal singleton classes passes the unweighted capacity test. After uniform replication to exercise the weighted path, the actual solver rejects it by a strict weighted deficit.

The test harness invokes the production search and compares it against literal Cartesian enumeration of every residue assignment. All 256 subsets of the Boolean 3-cube agreed with enumeration, both as ordinary rows and after replication. Of 180 additional generated matrices, the oracle found 142 coverable and 38 noncoverable, again with complete agreement. [Test receipt](threshold-cases.json)

## Lifting and the step

The independent replay accounted for every odd prime through 2000. Eighty groups remove 251 of the 302 primes, leaving the 51 checked above. Each of the 56 exact two-coordinate frequency maxima equals the published cap. Group 6 is tightest with cost $28217/28561<1$. Shared prime-period factors do not invalidate the union bound. The proof of the lifting direction and explicit dependent-grid and equality examples are documented separately. [Lifting audit](PEEL-AUDIT.md)

Suppose every odd prime factor of a proposed positive step $d$ is at most 2000. Fix one input parity that occurs in the progression. Select at each prime dividing $d$ the target class of the progression modulo that prime, and assign any classes to the other tested primes. The failure of this stronger cover supplies an admissible shift $u$ with odd residual and with no odd prime factor of $d$ dividing the residual. On the chosen parity refinement modulo $\operatorname{lcm}(2,d)$ that residual is therefore a unit. Dirichlet's theorem produces arbitrarily large odd primes in the residual class. Adding $u$ then gives represented integers in the original progression. This is the implication used to exclude a full progression of counterexamples with such a step.

The first prime above 2000 is 2003. With the earlier requirement of at least 25 distinct odd prime factors, every counterexample-progression step is at least $2003$ times the product of the first 24 odd primes. The verified value is **2309026315891436702390231800552753704105**. This arithmetic uses a necessary bound on the largest prime and a separate necessary bound on the count. The source of the latter is the earlier 24-prime exclusion. An isolated counterexample need not lie in a full progression of counterexamples. [Arithmetic receipt](step-bound.json)

## Replay

Run `bash replay.sh /path/to/weighted-cover` from this directory. The argument is the directory containing the pinned `weighted-core.cpp` and `b2000` packet. The replay uses Python 3, NumPy and a C++17 compiler. It regenerates the binary witnesses in a temporary directory, checks them, compares stdout and all verification receipts with the archived files, and cleans up its temporary directory. The numerical exclusion and this independent audit have computational and mathematical scope. They do not establish pointwise primality for A154258.
