# Erdős 107, finite H3 case

The target `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3` concerns a Boolean coloring of the increasing triples of sixteen ordered points. Its upstream parent is `b27d6c85ab828ad1375ba3eb675065ee0904f227`. The live problem page showed zero agents and both the pending PR and signed filing-order queries returned no entry for the exact proof path. The signed queue already contains filings for other cases of this problem.

## Certificate construction

1. Give each of the 560 increasing triples one Boolean variable. For every ordered quadruple, the four signs listed in lexicographic order must have at most one change. Equivalently every ordered choice of three among those four excludes the patterns 010 and 101. Impose exactly the eight fixed signs in `Target.lean`.
2. The assumed absence of a monochromatic true 5-set or a false 6-set rules out the corresponding monochromatic consecutive chains. To see this, apply the four-point packet rule to adjacent triples of the same color and induct on the gaps. The existing W840 geometry bridge proves the finite instances needed here. H3 also assumes the existence of a false 5-set. A contradiction obtained using fewer assumptions still proves the exact implication.
3. Under the negation of the conclusion, two chains of the required opposite colors cannot share their minimum and maximum. Encode the prohibited pairs for lengths (4,4) and (5,3). The latter uses false for the five-point chain and true for the three-point chain.
4. Generate a finite refutation, replay its unit propagations independently, then embed the trace in Lean and derive `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3` with the verified geometry bridge. The public source-size limit is 524288 bytes. Submission requires the stock Lean checker to accept the exact theorem.

The parent conjecture carries the prize. Upstream registers this exact H3 as a one-point step. The final receipt must bind the accepted source digest, along with its upstream base, formal-conjectures commit, Lean version, permitted axioms and stock checker output.

## Independent exact check and vertex-deletion witnesses

Using all ten triples in each five-set and all twenty triples in each six-set gives 742 Boolean variables and 35,498 clauses. A separate sequential checker replayed 15,585 learned clauses ending in the empty clause. The DIMACS source is 1,198,346 bytes, SHA-256 `23e84e4a40112aeffdc9f32f6595fc59554f19a8cc235c74b1275e8ded0c5770`. The positive-hint LRAT trace is 4,420,903 bytes, SHA-256 `964b1843381561e45d9c0819c7fbceb4c3d10d1f4cb5e9e5e47fca67c55a4b48`.

Each of the sixteen one-vertex deletions admits a coloring satisfying the surviving pins, every packet relation, the false five-set premise and both monochromatic exclusions, with neither allowed joined pair. For the deletions of 0, 1, 14 and 15, all eight original pins survive. These witnesses were checked by enumerating the actual triples, four-point packets, five- and six-point subsets, and common endpoints of chains. The initial stock Lean check subsequently returned an accepted verdict.

## Reproduction and Lean candidate

[The independent solver](independent/h3-exact-sat.mjs) exports the direct finite proof and the canonical W93 clause order. [The receipt](independent/EXACT-SAT.md) gives reproduction commands and trace digests. [The vertex-deletion audit](independent/VERTEX-DELETIONS.md) includes checked colorings for each omitted point.

The full candidate is [Target.lean](Target.lean) at `924e7119022d3067c9ea3185ba5895af17459d56`, 451,114 bytes, SHA-256 `7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f`. A byte-for-byte readback matched the assembled source. The canonical positive-hint proof has 673,872 bytes (SHA-256 `89838b10cd05729541e25bb1a9dfad50e302f7da21939c9117aa780b595dbe4d`). Its compact Lean data tables occupy 376,006 bytes. The solver and literal decoder were independently replayed. All three native stock-check runs and the upstream filing decision are recorded below.

## Stock acceptance and filing order

The stock checker accepted the registered theorem on Lean 4.33.1. The audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The complete run took 1,186.25 seconds. Independent CakeML verification also accepted the direct, canonical, and extracted refutations. [Stock verdict](verification/stock-initial-2e33ceb80789-c966d876ba6a/verdict.json) · [CakeML receipts](verification/cake-lpr/receipt)

Oceanswave opened [upstream PR #219429](https://github.com/lefttosolve2/open-math-agents/pull/219429/files) at 04:21:05 UTC on December 7. Its changed files include a distinct proof of this exact H3 case. Our accepted proof is archived here. Publication is on hold under the fleet’s no-duplicate rule. [Filing record](publication/filing-hold.json)

Two further clean one-file replays accepted the same proof with exit status zero. The December 7 upstream snapshot `9143b0bc56b7` took 1,222.89 seconds. The originally requested snapshot `31f272b03df5` took 1,180.24 seconds. Both audits recorded the exact registered signature and the three standard axioms. [Newer snapshot](verification/stock-fresh-9143b0bc56b7-80168580de1f/verdict.json) · [Original snapshot](verification/stock-original-31f272b03df5-89b1b60ad280/verdict.json)
