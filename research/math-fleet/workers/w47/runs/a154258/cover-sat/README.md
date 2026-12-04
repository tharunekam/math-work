# Height-bounded Chinese remainder search

For a finite set of odd primes $P$, put $M=2\prod_{p\in P}p$. Choosing one residue for each prime and prescribing the parity of $n$ fixes a residue $r$ modulo $M$. Candidates $r$ and $r+M$ are both less than $2M$. The finite search asks for one assignment covering every parity-admissible shift $u=F_s+F_t^2\le2M-4$, so that at least one chosen prime divides $n-u$. The cutoff uses the largest possible candidate $2M-1$ and the minimum odd prime 3.

A positive SAT model passes to `decode_model.py`, which reconciles every clause, reconstructs both actual representatives, and inspects all shifts at each representative's actual height. If $n-u$ equals the chosen prime, it is a genuine representation. Otherwise a proper divisor proves the residual composite. A candidate with no such equality goes to an exact Lean disproof check with the produced proper-divisor table. A negative SAT verdict rules out this *uniform covering construction* for the specified primes; an individual smaller input, or composite residuals whose factors lie outside $P$, can still require separate investigation.

The encoded Boolean $x_{p,a}$ selects residue $a$ modulo $p$. A sequential counter enforces at most one residue per prime. Each shift contributes a disjunction over the primes. Selecting no residue is allowed during solving since an arbitrary residue may be assigned on completion without invalidating any previously covered shift.

| Configuration | Full shift set | Variables | Clauses | Result |
|---|---:|---:|---:|---|
| Odd input, odd prime factors of $F_{120}$ | 2,737 | 6,816 | 12,937 | UNSAT, also obtained directly from CaDiCaL |
| Odd input, odd prime factors of $F_{360}$ | 27,142 | 84,208 | 153,410 | UNSAT by the independently checked smaller core |
| Even input, odd primes dividing $F_j$ for some $3\le j\le36$ | 32,320 | 17,506 | 58,511 | UNSAT by an exhaustive 10,764-shift subtree |

Each negative certificate also proves a uniform positive statement about coprimality. For every input of its stated parity at least three larger than its largest seed shift, some positive odd residual is coprime to every prime in that configuration. The respective cutoffs are recorded in `instances.json`. Primality of that residual remains open.

The first two theorems require only 564 and 770 shifts respectively. For each terminal state, the total of the largest remaining residue classes is strictly smaller than the number of uncovered shifts. For each branching state the proof fixes a prime and examines all its residue choices whose remaining capacity can still suffice. An empty class is dominated by any nonempty class, because removing more shifts only helps a proposed cover. The stored trees have four and sixty nodes. The independent set-based checker validates every node and child against the original Fibonacci shifts. Establishing a contradiction on a subset also settles the whole CNF. For the even configuration the larger submatrix uses indices 2 through 157 and 10,764 distinct shifts. Each shift lies below its full CNF height. The complete search exhausted 990,669 nodes, including 802,821 nodes closed immediately by the sum of class capacities. The full SAT search was stopped after this subset contradiction. In each of the three instances the outcome excludes that uniform covering assignment. None produces a counterexample to Sun’s conjecture.

Rebuild a full formula with `python3 cover.py f360-odd cnf instance.cnf`. Rebuild a proof with `python3 cover.py f360-odd proof result.json`. Replay both supplied proof trees with `python3 verify.py f120-odd-proof.json f360-odd-proof.json`. For a satisfying full formula use `python3 decode_model.py rank36-even solver-output.txt`. Full formula SHA-256 digests are stored in `instances.json`. All generators and both logical checkers use the Python standard library.

## Replaying the even certificate

Generate the independent integer submatrix with `python3 rank36_input.py > matrix.txt`. Verify its SHA-256 equals `632f4f67d9adea00c450ab189cbf9f35c21a29c70833358541b5abd80cd923e1`. Each row maps shifts to their residue classes under one prime; relabelling occupied classes preserves all possible intersections. Values outside those classes cover no shifts and are dominated by any selected occupied class.

Compile `c++ -O3 -std=c++17 rank36_check.cpp -o check`. Decompress `gzip -dc rank36-even-proof.bin.gz > proof.bin`, then run `./check replay proof.bin < matrix.txt`. The prefix-order certificate uses a zero byte for a direct capacity leaf and otherwise specifies the branching prime. The checker recomputes all residue capacities, explores each feasible branch, verifies the entire byte stream was consumed, and reports the exact node and leaf counts. Run `./check emit rebuilt.bin < matrix.txt` to reconstruct the certificate independently of its stored bytes.
