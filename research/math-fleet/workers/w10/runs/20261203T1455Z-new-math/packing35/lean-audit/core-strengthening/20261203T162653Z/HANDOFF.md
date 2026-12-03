# Bounded quadrant-core strengthening handoff

The audit completed in 98.67 seconds total wall time. It read the finalized
parent log with SHA-256 `d419e75807e3d1f9169e57c17161daed814c1f2cbf37a6c654000dc030e40f52` and did not change any
loop, oracle, or model source. The snapshot contains 788 cores: 784 current
cores plus four prior controls.

Removing the selected pattern flag first gave 318 UNSAT results (40.4%),
456 SAT results, and fourteen UNKNOWN results. The UNKNOWN cases kept their
assumptions. Bounded deletion minimization then removed other literals only
when the reduced assumptions were UNSAT. No minimality claim is made.

MiniSat22 independently replayed each final primary-confirmed candidate.
**312 smaller cores are ready**, all pattern-free. Six further candidates
returned UNKNOWN on that replay and were not exported. The ready cores have
6484 original literals and 4347 strengthened literals, a
33.0% reduction. Median size changed from
18 to 13; maximum size changed
from 59 to 25. Counts by quadrant are
{"0": 74, "1": 73, "2": 94, "3": 71}.

## Ready input

`ready-clauses.jsonl` contains each clause, its retained core, original core,
source parent ID, quadrant, exact master/oracle CNF hashes, and both solver
statuses. Its SHA-256 is `40514c018872781b0e0935e23791b3f5bcdd5d4c2b6bf28b3e9f369673a5d5af`.
All retained literals refer to the original interface placement IDs 1–756.
The negated core is a necessary interface clause; D4 transport can use the
already audited symmetry machinery after checking the same master hash.

**Scope must stay explicit:** pattern-free means independent of which of the
658 catalogued three-hole patterns is selected. The oracle still requires
exactly three holes and membership in that catalog. These clauses are ready
for the existing C3333X3 master, whose SHA-256 is
`b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de`. General-budget models require an appropriate
exact-three-hole/catalog guard before reusing them.

The ready clauses were sent to the scout and root. No clause was inserted
into their live loop by this worker. Independent solver agreement is not a
formal proof certificate; no full-root result or acceptance is claimed.
