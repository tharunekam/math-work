# Finite sign case on 16 ordered points

The reduction credited to @paulogeyer fixes seven signs. Its conclusion is the existence of oppositely colored chains of sizes (4,4) or (5,3) sharing their endpoints. Assuming neither exists yields a finite unsatisfiable system. Ordered triples a<b<c use variable 1 + C(c,3) + C(b,2) + a, giving 560 Boolean variables. The four-point packet excludes alternation on any three of its four ordered signs. Monochromatic chains on five true or six false points are inadmissible by packet propagation. Each forbidden joined configuration contributes a clause fixing its consecutive triples.

CaDiCaL produced a clause derivation ending in the empty clause. A standalone Python checker replayed every unit hint and required the final hint in each derivation to give a conflict. The first proof retains 4,060 derived clauses; re-solving on successively reduced cores yields 3,600 derived clauses and 59,220 hints. This replay verifies Boolean unsatisfiability. The statement-level Lean bridge and official verdict are separate milestones.

Reproduce with Python and CaDiCaL 2.1.2 from the Lean 4.33.1 release:

```sh
python finite_case.py /tmp/erdos107-sign
cadical --no-binary --lrat /tmp/erdos107-sign/input.cnf /tmp/erdos107-sign/proof.lrat > /tmp/erdos107-sign/solver.log
# CaDiCaL reports UNSAT with exit code 20.
python trim_lrat.py /tmp/erdos107-sign
python refine_core.py /tmp/erdos107-sign /tmp/erdos107-small
```

The compact receipt and digests refer to r2-s0 in the smaller run. The three rounds resolve successively smaller source cores. Original-clause records retain their ordered points, kind, and literals for the independent Lean encoding.
