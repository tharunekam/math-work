# OEIS selection audit: compact continuation record

Scope: read-only candidate screening by runtime_setup; no claim, proof submission, or repository mutation. The Erdos30 lower-bound claim remains active and unresolved. All timestamps refer to 2026-12-04 UTC.

## Authoritative local snapshots

- Exact stated sources: `../context-47427830557/noncanonical_statement_sources.json` (15,804 roots, 6,488 OEIS before pending subtraction).
- Original uncontributed catalog: `../context-47426580256/noncanonical_uncontributed_catalog.json` (384 OEIS). Subtracting the newer source pool leaves 383; only A093525 was newly stated.
- Bulk pending audit: `../pending-47430365831/remaining-stated-catalog.json` (3,962 roots; 2,943 OEIS), `remaining-uncontributed-catalog.json` (62 OEIS), `excluded-root-ids.json`, `compact-target-index.json`.
- Bulk upstream inventory run 47430365831 completed at 21:59:50Z. This is a conservative filter, not final claim clearance. Fresh exact PR, modern/legacy claims, and live-site checks are still required.
- Older helper: `oeis-uncontributed-after-newsource-subtraction.json` contains the 383 records, now superseded for pending filtering.

## Current strongest unstated lead: A003440

Survives bulk filter. Original K. A. Post report, *Binary Sequences with Restricted Repetitions* (1974), https://pure.tue.nl/ws/portalfiles/portal/2110237/252858.pdf, explicitly defines a(r,s) as the number of binary words with r zeros and s ones, beginning with zero, with no run of length three; a(0,0)=1. Root sequence is a(n,n).

The original report proves the bivariate generating function `(1+x+x^2)/(1-(x+x^2)(y+y^2))`, the algebraic diagonal generating function labeled conjectural in OEIS, and a fifth-order recurrence. Thus no new number-theoretic breakthrough is required. A faithful formalization can start from finite word counts or an independently justified run-composition sum; defining the sequence by the target conjectured recurrence itself would be circular. Potential route: run decomposition, finite binomial sum, exact creative-telescoping certificate or formal diagonal extraction, coefficient recurrence. The formal engineering effort is not yet certified complete. No claim or proof work has started.

OEIS source: https://oeis.org/A003440. Other primary paper: https://jl.baril.u-bourgogne.fr/pathwall.pdf (Baril–Ramirez, Discrete Mathematics 348 (2025) 114268). No full proof route is being claimed merely from those references.

## Misleading conditional docstrings

A176881, A188269, A144131 all survive pending subtraction, but exact `main` signatures omit the conjectural assumptions in their comments. A176881 is unconditional Polignac-type infinitude; A188269 and A144131 are unconditional infinitude of quartic prime values. These cannot be solved by adding Polignac/Bunyakovsky assumptions: that would weaken the upstream statement. Parent notified; parent separately owns A176881 screening.

## Prior mathematical screens with no complete route

- A352742: known failure at n=28 uses huge minimal value 265^28. A candidate alone does not prove required minimality.
- A401365: analytic negative Liouville-sum behavior at enormous scale; no practical finite certificate.
- A319116: coefficient-sign comparison entails analytic/Diophantine control.
- A394410: sequence terms 3,5,17,157 are prime; 12469 is composite, so a factor for its cyclotomic expression does not satisfy the conjecture hypothesis. Small divisor search for 17/157 found none.
- A277439: exact rational recurrence checked through20,000 with no counterexample; no general proof.
- A360053: Wieferich-style square factor issue; known examples do not immediately give a hypothesis-valid counterexample.
- A345647: weak Grimm-type prime-free-interval claim.
- A095259: greedy divisor permutation remains unresolved.
- A265196: first Borwein conjecture has deep known proof; formalization would be substantial.
- A258326: reduces to consecutive prime-gap product bound, still deep.
- A397260: digit-product divisor record families; no general route.
- A364297: prime-index-shift fixed-point conjecture; no route yet.
- A186891: Stern-polynomial irreducibility at every prime; survives bulk filter; bounded exact factor search not yet performed.

## Faithfulness exclusions

Reject proofs of altered definitions or tautologies: A037109 (trajectory uniqueness instead of Collatz convergence), A383922 (single fusible value), A389614 (target formula baked into definition), A019319 (hardcoded eventual chess counts), A272688 (hardcoded antibracket constants), A271673 (hardcoded nonnegative list), A276817 (hardcoded finite values), A211008 (a(n)=a(n)).

## Other unstated leads and limits

A245219 has a full primary Putnam2020 B6 solution relating a continued-fraction supremum to a Beatty sequence; this requires substantial continued-fraction and supremum machinery. A275888 is now proved in Ho2026, *Greedy queens and the golden ratio*, arXiv:2609.31336; finite-word bound derives from the greedy-queens system, whose full formal bridge must be established. A013640's numerical dip is insufficient without a genuine polytope/f-vector realization. A189124/A189125 require exact integer-complexity lower bounds, not only short arithmetic expressions. Several other remaining entries are merely historical comments about known deep theorems rather than bounded elementary roots.

## Known prior open-work exclusions

The following OEIS IDs were individually found occupied before the bulk inventory: A279048, A181123, A093525, A234316, A105880, A347840, A259207, A173515, A145027, A342916, A147299, A225855, A352655, A265402. Partial or batch work was found for A007675, A073761, A371916, A398768, A398769, A249903, A362466, A088783, A120299, A275786, A066674, A357506, A347928, A375345, A046932. Those old observations are historical screening results; use the new bulk index and a fresh query for final decisions.

Additional exclusions supplied by upstream_cleanup: A230369, A203524, A203527, A099617, A093600, A290815, A160469, A185726, A237671, A288247, A252486, A252487, A247824. Their historical details are in `selection-followon-exclusions-20261204t2124z.json` and earlier selection files.
